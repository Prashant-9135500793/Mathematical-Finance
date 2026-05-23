# =============================================================================
# Bayesian Regime-Switching Stochastic Market Simulator
# Using Hidden Markov Models, GBM, MCMC-Based Inference
# Shiny Dashboard Application
# =============================================================================

library(shiny)
library(shinydashboard)
library(ggplot2)
library(dplyr)
library(reshape2)
library(gridExtra)
library(plotly)
library(DT)
library(coda)
library(quantmod)
library(TTR)

# =============================================================================
# CORE MATHEMATICAL FUNCTIONS
# =============================================================================

# --- Module 1: Simulate / Load Market Data ---
simulate_market_data <- function(n = 500, seed = 42) {
  set.seed(seed)
  # Simulate regime-switching returns
  regimes    <- c("Bull", "Bear", "Crisis", "Recovery")
  regime_mu  <- c(0.001, -0.0008, -0.003, 0.0015)
  regime_sig <- c(0.010,  0.015,  0.030,  0.018)

  # Generate hidden state sequence (simple Markov chain)
  P <- matrix(c(
    0.92, 0.04, 0.02, 0.02,
    0.05, 0.88, 0.05, 0.02,
    0.02, 0.08, 0.85, 0.05,
    0.05, 0.03, 0.02, 0.90
  ), nrow = 4, byrow = TRUE)

  states <- integer(n)
  states[1] <- 1
  for (t in 2:n) {
    states[t] <- sample(1:4, 1, prob = P[states[t-1], ])
  }

  # Generate returns from regime-specific GBM
  returns <- numeric(n)
  for (t in 1:n) {
    returns[t] <- rnorm(1, regime_mu[states[t]], regime_sig[states[t]])
  }

  # Build price series
  prices <- 100 * cumprod(1 + returns)
  dates  <- seq(Sys.Date() - n + 1, Sys.Date(), by = "day")

  data.frame(
    date    = dates,
    price   = prices,
    returns = returns,
    true_regime = regimes[states],
    regime_id   = states
  )
}

# --- Module 2: Data Processing ---
compute_features <- function(df) {
  n <- nrow(df)
  df$log_return   <- c(NA, diff(log(df$price)))
  df$roll_vol     <- c(rep(NA, 19), sapply(20:n, function(i)
    sd(df$log_return[(i-19):i], na.rm = TRUE)))
  df$roll_mean    <- c(rep(NA, 19), sapply(20:n, function(i)
    mean(df$log_return[(i-19):i], na.rm = TRUE)))
  df$price_norm   <- (df$price - min(df$price)) / (max(df$price) - min(df$price))
  df
}

# --- Module 3: Hidden Markov Model (Baum-Welch / Viterbi) ---
# Simple 2-state Gaussian HMM implemented from scratch
hmm_fit <- function(returns, n_states = 2, max_iter = 100, tol = 1e-6) {
  n  <- length(returns)
  K  <- n_states
  returns <- returns[!is.na(returns)]
  n  <- length(returns)

  # Initialize parameters
  set.seed(123)
  # Split returns into K quantile groups for initial mu
  qs  <- quantile(returns, seq(0, 1, length.out = K + 1))
  mu  <- sapply(1:K, function(k) mean(returns[returns >= qs[k] & returns <= qs[k+1]]))
  mu  <- ifelse(is.nan(mu), mean(returns), mu)
  sig <- rep(sd(returns), K)
  pi  <- rep(1/K, K)
  A   <- matrix(1/K, K, K)  # transition matrix

  log_lik_old <- -Inf

  for (iter in 1:max_iter) {
    # --- Forward pass ---
    alpha <- matrix(0, n, K)
    scale <- numeric(n)
    for (k in 1:K) alpha[1, k] <- pi[k] * dnorm(returns[1], mu[k], sig[k])
    scale[1] <- sum(alpha[1, ])
    alpha[1, ] <- alpha[1, ] / scale[1]

    for (t in 2:n) {
      for (k in 1:K) {
        alpha[t, k] <- sum(alpha[t-1, ] * A[, k]) * dnorm(returns[t], mu[k], sig[k])
      }
      scale[t] <- sum(alpha[t, ])
      if (scale[t] == 0) scale[t] <- 1e-300
      alpha[t, ] <- alpha[t, ] / scale[t]
    }

    # --- Backward pass ---
    beta <- matrix(1, n, K)
    for (t in (n-1):1) {
      for (k in 1:K) {
        beta[t, k] <- sum(A[k, ] * sapply(1:K, function(j)
          dnorm(returns[t+1], mu[j], sig[j])) * beta[t+1, ])
      }
      beta[t, ] <- beta[t, ] / max(beta[t, ], 1e-300)
    }

    # --- Gamma and Xi ---
    gamma <- alpha * beta
    gamma <- gamma / rowSums(gamma)

    xi <- array(0, dim = c(n-1, K, K))
    for (t in 1:(n-1)) {
      for (i in 1:K) {
        for (j in 1:K) {
          xi[t, i, j] <- alpha[t, i] * A[i, j] *
            dnorm(returns[t+1], mu[j], sig[j]) * beta[t+1, j]
        }
      }
      xi[t, , ] <- xi[t, , ] / max(sum(xi[t, , ]), 1e-300)
    }

    # --- M-step: update parameters ---
    pi  <- gamma[1, ]
    for (i in 1:K) {
      for (j in 1:K) {
        A[i, j] <- sum(xi[, i, j]) / max(sum(gamma[1:(n-1), i]), 1e-300)
      }
    }
    A <- A / rowSums(A)

    for (k in 1:K) {
      gk    <- gamma[, k]
      mu[k] <- sum(gk * returns) / max(sum(gk), 1e-300)
      sig[k] <- sqrt(sum(gk * (returns - mu[k])^2) / max(sum(gk), 1e-300))
      sig[k] <- max(sig[k], 1e-6)
    }

    log_lik <- sum(log(scale))
    if (abs(log_lik - log_lik_old) < tol) break
    log_lik_old <- log_lik
  }

  # Viterbi decoding
  viterbi <- integer(n)
  delta   <- matrix(0, n, K)
  psi     <- matrix(0, n, K)
  for (k in 1:K) delta[1, k] <- log(pi[k] + 1e-300) + dnorm(returns[1], mu[k], sig[k], log = TRUE)
  for (t in 2:n) {
    for (k in 1:K) {
      vals       <- delta[t-1, ] + log(A[, k] + 1e-300)
      psi[t, k]  <- which.max(vals)
      delta[t, k] <- max(vals) + dnorm(returns[t], mu[k], sig[k], log = TRUE)
    }
  }
  viterbi[n] <- which.max(delta[n, ])
  for (t in (n-1):1) viterbi[t] <- psi[t+1, viterbi[t+1]]

  # Order states by mu (ascending)
  ord     <- order(mu)
  mu      <- mu[ord]
  sig     <- sig[ord]
  gamma_o <- gamma[, ord]
  vit_o   <- match(viterbi, ord)

  list(
    mu = mu, sigma = sig, pi = pi[ord],
    transition = A[ord, ord],
    gamma = gamma_o,
    states = vit_o,
    log_lik = log_lik,
    n_iter = iter,
    AIC = -2 * log_lik + 2 * (K^2 + 2*K - 1),
    BIC = -2 * log_lik + log(n) * (K^2 + 2*K - 1)
  )
}

# --- Module 4: GBM Simulation ---
simulate_gbm_paths <- function(S0, mu, sigma, T_days, n_paths, dt = 1/252) {
  n_steps <- T_days
  paths   <- matrix(S0, nrow = n_steps + 1, ncol = n_paths)
  for (i in 1:n_paths) {
    Z <- rnorm(n_steps)
    for (t in 1:n_steps) {
      paths[t+1, i] <- paths[t, i] * exp((mu - 0.5 * sigma^2) * dt + sigma * sqrt(dt) * Z[t])
    }
  }
  paths
}

# Regime-switching GBM
simulate_regime_gbm <- function(S0, mus, sigmas, trans_mat, T_days, n_paths, dt = 1/252) {
  K <- length(mus)
  n_steps <- T_days
  paths   <- matrix(S0, nrow = n_steps + 1, ncol = n_paths)
  for (i in 1:n_paths) {
    state <- sample(1:K, 1)
    for (t in 1:n_steps) {
      Z       <- rnorm(1)
      mu_t    <- mus[state]
      sig_t   <- sigmas[state]
      paths[t+1, i] <- paths[t, i] * exp((mu_t - 0.5 * sig_t^2) * dt + sig_t * sqrt(dt) * Z)
      state <- sample(1:K, 1, prob = trans_mat[state, ])
    }
  }
  paths
}

# --- Module 5: Bayesian MCMC (Metropolis-Hastings for mu and sigma) ---
mcmc_bayesian <- function(returns, n_iter = 3000, burn_in = 500, seed = 42) {
  set.seed(seed)
  returns <- returns[!is.na(returns)]
  n <- length(returns)

  # Priors: mu ~ N(0, 0.01), log(sigma) ~ N(-4, 1)
  log_posterior <- function(mu, log_sig) {
    sig <- exp(log_sig)
    ll  <- sum(dnorm(returns, mu, sig, log = TRUE))
    lp_mu  <- dnorm(mu, 0, 0.01, log = TRUE)
    lp_sig <- dnorm(log_sig, -4, 1, log = TRUE)
    ll + lp_mu + lp_sig
  }

  # Starting values
  mu_cur     <- mean(returns)
  lsig_cur   <- log(sd(returns))
  lp_cur     <- log_posterior(mu_cur, lsig_cur)

  mu_chain   <- numeric(n_iter)
  sig_chain  <- numeric(n_iter)
  accept     <- 0

  # Proposal SDs
  prop_sd_mu  <- 0.0005
  prop_sd_sig <- 0.05

  for (i in 1:n_iter) {
    # Propose
    mu_prop   <- mu_cur   + rnorm(1, 0, prop_sd_mu)
    lsig_prop <- lsig_cur + rnorm(1, 0, prop_sd_sig)
    lp_prop   <- log_posterior(mu_prop, lsig_prop)

    # Accept / reject
    if (log(runif(1)) < lp_prop - lp_cur) {
      mu_cur   <- mu_prop
      lsig_cur <- lsig_prop
      lp_cur   <- lp_prop
      accept   <- accept + 1
    }
    mu_chain[i]  <- mu_cur
    sig_chain[i] <- exp(lsig_cur)
  }

  # Post burn-in
  mu_post  <- mu_chain[(burn_in+1):n_iter]
  sig_post <- sig_chain[(burn_in+1):n_iter]

  list(
    mu_chain  = mu_chain,
    sig_chain = sig_chain,
    mu_post   = mu_post,
    sig_post  = sig_post,
    accept_rate = accept / n_iter,
    mu_mean  = mean(mu_post),
    mu_sd    = sd(mu_post),
    sig_mean = mean(sig_post),
    sig_sd   = sd(sig_post),
    mu_ci    = quantile(mu_post, c(0.025, 0.975)),
    sig_ci   = quantile(sig_post, c(0.025, 0.975)),
    ess_mu   = effectiveSize(mu_post),
    ess_sig  = effectiveSize(sig_post)
  )
}

# --- Module 7: Risk Engine ---
compute_risk_metrics <- function(paths, confidence = 0.95) {
  final_prices <- paths[nrow(paths), ]
  S0           <- paths[1, 1]
  returns_mc   <- (final_prices - S0) / S0

  var_level <- quantile(returns_mc, 1 - confidence)
  cvar      <- mean(returns_mc[returns_mc <= var_level])

  # Max drawdown for each path
  max_dd <- apply(paths, 2, function(p) {
    peak <- cummax(p)
    dd   <- (p - peak) / peak
    min(dd)
  })

  # Sharpe (annualised, assuming 252 trading days)
  T_days  <- nrow(paths) - 1
  ann_ret <- mean(returns_mc) * (252 / T_days)
  ann_vol <- sd(returns_mc) * sqrt(252 / T_days)
  sharpe  <- ann_ret / ann_vol

  list(
    VaR         = var_level,
    CVaR        = cvar,
    Sharpe      = sharpe,
    MaxDrawdown = mean(max_dd),
    ProbLoss    = mean(returns_mc < 0),
    ProbGain10  = mean(returns_mc > 0.10),
    MeanReturn  = mean(returns_mc),
    StdReturn   = sd(returns_mc),
    final_prices = final_prices,
    returns_mc   = returns_mc
  )
}

# =============================================================================
# SHINY UI
# =============================================================================
ui <- dashboardPage(
  skin = "blue",
  dashboardHeader(title = "Bayesian Market Simulator"),

  dashboardSidebar(
    sidebarMenu(
      menuItem("Overview",        tabName = "overview",   icon = icon("home")),
      menuItem("Market Data",     tabName = "data",       icon = icon("chart-line")),
      menuItem("Regime Detection",tabName = "hmm",        icon = icon("project-diagram")),
      menuItem("GBM Simulation",  tabName = "gbm",        icon = icon("random")),
      menuItem("Bayesian MCMC",   tabName = "mcmc",       icon = icon("brain")),
      menuItem("Risk Analysis",   tabName = "risk",       icon = icon("shield-alt")),
      menuItem("Diagnostics",     tabName = "diag",       icon = icon("stethoscope"))
    ),
    hr(),
    h5("Simulation Controls", style = "padding-left:15px; color:#b8c7ce;"),
    sliderInput("n_days",    "Historical Days",   min=200, max=1000, value=500, step=50),
    sliderInput("n_states",  "HMM States",        min=2,   max=4,    value=2,   step=1),
    sliderInput("n_paths",   "MC Paths",          min=100, max=2000, value=500, step=100),
    sliderInput("forecast_days", "Forecast Days", min=30,  max=252,  value=60,  step=10),
    sliderInput("mcmc_iter", "MCMC Iterations",   min=1000,max=10000,value=3000,step=500),
    sliderInput("confidence","VaR Confidence",    min=0.90,max=0.99, value=0.95,step=0.01),
    numericInput("seed",     "Random Seed",       value=42, min=1, max=9999),
    actionButton("run_sim",  "Run Simulation", icon=icon("play"),
                 style="color:#fff; background-color:#3c8dbc; border-color:#367fa9; width:90%; margin:10px 5px;")
  ),

  dashboardBody(
    tags$head(tags$style(HTML("
      .content-wrapper { background-color: #f4f6f9; }
      .box { border-radius: 8px; }
      .info-box { border-radius: 8px; }
      .value-box { border-radius: 8px; }
    "))),

    tabItems(
      # ---- Overview Tab ----
      tabItem(tabName = "overview",
        fluidRow(
          box(width=12, status="primary", solidHeader=TRUE,
              title="Bayesian Regime-Switching Stochastic Market Simulator",
              h4("Mathematical Framework"),
              p("This simulator integrates:"),
              tags$ul(
                tags$li(strong("Hidden Markov Models (HMM):"), " Baum-Welch & Viterbi for regime detection"),
                tags$li(strong("Geometric Brownian Motion (GBM):"), " dSt = μ·St·dt + σ·St·dWt"),
                tags$li(strong("Regime-Switching GBM:"), " μ(Zt), σ(Zt) depend on hidden state"),
                tags$li(strong("Bayesian Inference:"), " P(θ|X) ∝ P(X|θ)·P(θ)"),
                tags$li(strong("MCMC (Metropolis-Hastings):"), " Posterior sampling for μ and σ"),
                tags$li(strong("Monte Carlo Risk Engine:"), " VaR, CVaR, Sharpe, Max Drawdown")
              )
          )
        ),
        fluidRow(
          valueBoxOutput("vbox_regime"),
          valueBoxOutput("vbox_var"),
          valueBoxOutput("vbox_sharpe")
        ),
        fluidRow(
          valueBoxOutput("vbox_mu"),
          valueBoxOutput("vbox_sigma"),
          valueBoxOutput("vbox_accept")
        ),
        fluidRow(
          box(width=12, status="info", solidHeader=TRUE, title="Price Series Overview",
              plotlyOutput("overview_price", height="350px"))
        )
      ),

      # ---- Market Data Tab ----
      tabItem(tabName = "data",
        fluidRow(
          box(width=8, status="primary", solidHeader=TRUE, title="Simulated Asset Price",
              plotlyOutput("price_plot", height="300px")),
          box(width=4, status="info", solidHeader=TRUE, title="Return Distribution",
              plotlyOutput("return_dist", height="300px"))
        ),
        fluidRow(
          box(width=6, status="warning", solidHeader=TRUE, title="Rolling Volatility (20-day)",
              plotlyOutput("vol_plot", height="250px")),
          box(width=6, status="success", solidHeader=TRUE, title="Log Returns Over Time",
              plotlyOutput("returns_plot", height="250px"))
        ),
        fluidRow(
          box(width=12, status="primary", solidHeader=TRUE, title="Data Summary",
              DTOutput("data_table"))
        )
      ),

      # ---- HMM Tab ----
      tabItem(tabName = "hmm",
        fluidRow(
          box(width=8, status="primary", solidHeader=TRUE, title="Hidden Regime Timeline",
              plotlyOutput("regime_timeline", height="300px")),
          box(width=4, status="info", solidHeader=TRUE, title="HMM Parameters",
              tableOutput("hmm_params"))
        ),
        fluidRow(
          box(width=6, status="warning", solidHeader=TRUE, title="State Posterior Probabilities",
              plotlyOutput("state_probs", height="280px")),
          box(width=6, status="success", solidHeader=TRUE, title="Transition Matrix Heatmap",
              plotlyOutput("trans_heatmap", height="280px"))
        ),
        fluidRow(
          box(width=12, status="primary", solidHeader=TRUE, title="Regime Return Distributions",
              plotlyOutput("regime_dist", height="280px"))
        )
      ),

      # ---- GBM Tab ----
      tabItem(tabName = "gbm",
        fluidRow(
          box(width=12, status="primary", solidHeader=TRUE,
              title="Monte Carlo GBM Paths (Standard vs Regime-Switching)",
              plotlyOutput("gbm_paths", height="400px"))
        ),
        fluidRow(
          box(width=6, status="info", solidHeader=TRUE, title="Standard GBM Confidence Bands",
              plotlyOutput("gbm_bands", height="300px")),
          box(width=6, status="warning", solidHeader=TRUE,
              title="Regime-Switching GBM Confidence Bands",
              plotlyOutput("rsgbm_bands", height="300px"))
        )
      ),

      # ---- MCMC Tab ----
      tabItem(tabName = "mcmc",
        fluidRow(
          box(width=6, status="primary", solidHeader=TRUE, title="MCMC Trace — μ (Drift)",
              plotlyOutput("trace_mu", height="250px")),
          box(width=6, status="primary", solidHeader=TRUE, title="MCMC Trace — σ (Volatility)",
              plotlyOutput("trace_sigma", height="250px"))
        ),
        fluidRow(
          box(width=6, status="info", solidHeader=TRUE, title="Posterior Density — μ",
              plotlyOutput("post_mu", height="250px")),
          box(width=6, status="info", solidHeader=TRUE, title="Posterior Density — σ",
              plotlyOutput("post_sigma", height="250px"))
        ),
        fluidRow(
          box(width=4, status="success", solidHeader=TRUE, title="MCMC Diagnostics",
              tableOutput("mcmc_diag")),
          box(width=8, status="warning", solidHeader=TRUE, title="Joint Posterior (μ, σ)",
              plotlyOutput("joint_post", height="280px"))
        )
      ),

      # ---- Risk Tab ----
      tabItem(tabName = "risk",
        fluidRow(
          valueBoxOutput("rbox_var"),
          valueBoxOutput("rbox_cvar"),
          valueBoxOutput("rbox_sharpe")
        ),
        fluidRow(
          valueBoxOutput("rbox_maxdd"),
          valueBoxOutput("rbox_prob_loss"),
          valueBoxOutput("rbox_prob_gain")
        ),
        fluidRow(
          box(width=8, status="danger", solidHeader=TRUE, title="Return Distribution & VaR",
              plotlyOutput("var_plot", height="300px")),
          box(width=4, status="warning", solidHeader=TRUE, title="Risk Metrics Table",
              tableOutput("risk_table"))
        ),
        fluidRow(
          box(width=12, status="info", solidHeader=TRUE, title="Simulated Final Price Distribution",
              plotlyOutput("final_dist", height="280px"))
        )
      ),

      # ---- Diagnostics Tab ----
      tabItem(tabName = "diag",
        fluidRow(
          box(width=6, status="primary", solidHeader=TRUE, title="Autocorrelation — μ chain",
              plotlyOutput("acf_mu", height="250px")),
          box(width=6, status="primary", solidHeader=TRUE, title="Autocorrelation — σ chain",
              plotlyOutput("acf_sig", height="250px"))
        ),
        fluidRow(
          box(width=6, status="info", solidHeader=TRUE, title="Running Mean — μ",
              plotlyOutput("running_mu", height="250px")),
          box(width=6, status="info", solidHeader=TRUE, title="Running Mean — σ",
              plotlyOutput("running_sig", height="250px"))
        ),
        fluidRow(
          box(width=12, status="success", solidHeader=TRUE, title="Model Evaluation Summary",
              tableOutput("eval_table"))
        )
      )
    )
  )
)

# =============================================================================
# SHINY SERVER
# =============================================================================
server <- function(input, output, session) {

  # Reactive: run everything on button press
  results <- eventReactive(input$run_sim, {
    withProgress(message = "Running simulation...", value = 0, {

      set.seed(input$seed)

      # Step 1: Market Data
      incProgress(0.1, detail = "Generating market data...")
      df <- simulate_market_data(n = input$n_days, seed = input$seed)
      df <- compute_features(df)

      # Step 2: HMM
      incProgress(0.2, detail = "Fitting Hidden Markov Model...")
      ret_clean <- df$log_return[!is.na(df$log_return)]
      hmm <- hmm_fit(ret_clean, n_states = input$n_states)

      # Align HMM states with full df
      n_ret <- length(ret_clean)
      df$hmm_state <- NA
      df$hmm_state[(nrow(df) - n_ret + 1):nrow(df)] <- hmm$states

      # Gamma columns
      for (k in 1:input$n_states) {
        col <- paste0("gamma_", k)
        df[[col]] <- NA
        df[[col]][(nrow(df) - n_ret + 1):nrow(df)] <- hmm$gamma[, k]
      }

      # Step 3: MCMC
      incProgress(0.3, detail = "Running Bayesian MCMC...")
      mcmc_res <- mcmc_bayesian(ret_clean, n_iter = input$mcmc_iter,
                                burn_in = round(input$mcmc_iter * 0.2),
                                seed = input$seed)

      # Step 4: GBM paths
      incProgress(0.4, detail = "Simulating GBM paths...")
      S0     <- tail(df$price, 1)
      mu_b   <- mcmc_res$mu_mean * 252
      sig_b  <- mcmc_res$sig_mean * sqrt(252)

      gbm_paths <- simulate_gbm_paths(
        S0     = S0,
        mu     = mu_b,
        sigma  = sig_b,
        T_days = input$forecast_days,
        n_paths = input$n_paths
      )

      # Regime-switching GBM
      rs_mus   <- hmm$mu * 252
      rs_sigs  <- hmm$sigma * sqrt(252)
      rsgbm_paths <- simulate_regime_gbm(
        S0       = S0,
        mus      = rs_mus,
        sigmas   = rs_sigs,
        trans_mat = hmm$transition,
        T_days   = input$forecast_days,
        n_paths  = input$n_paths
      )

      # Step 5: Risk
      incProgress(0.5, detail = "Computing risk metrics...")
      risk <- compute_risk_metrics(gbm_paths, confidence = input$confidence)
      risk_rs <- compute_risk_metrics(rsgbm_paths, confidence = input$confidence)

      incProgress(1, detail = "Done!")
      list(df=df, hmm=hmm, mcmc=mcmc_res, gbm=gbm_paths, rsgbm=rsgbm_paths,
           risk=risk, risk_rs=risk_rs, S0=S0, ret_clean=ret_clean)
    })
  }, ignoreNULL = FALSE)

  # Initialize with default run
  observe({ results() })

  # ============ OVERVIEW ============
  output$vbox_regime <- renderValueBox({
    r <- results()
    n_st <- input$n_states
    lbl  <- if (n_st == 2) c("Bear","Bull")[tail(r$hmm$states,1)] else
            paste0("State ", tail(r$hmm$states,1))
    valueBox(lbl, "Current Detected Regime", icon=icon("flag"), color="blue")
  })
  output$vbox_var <- renderValueBox({
    r <- results()
    valueBox(sprintf("%.2f%%", r$risk$VaR * 100), paste0("VaR (", round(input$confidence*100), "%)"),
             icon=icon("exclamation-triangle"), color="red")
  })
  output$vbox_sharpe <- renderValueBox({
    r <- results()
    valueBox(sprintf("%.3f", r$risk$Sharpe), "Sharpe Ratio",
             icon=icon("chart-bar"), color="green")
  })
  output$vbox_mu <- renderValueBox({
    r <- results()
    valueBox(sprintf("%.5f", r$mcmc$mu_mean), "Posterior μ (daily)",
             icon=icon("arrow-trend-up"), color="yellow")
  })
  output$vbox_sigma <- renderValueBox({
    r <- results()
    valueBox(sprintf("%.5f", r$mcmc$sig_mean), "Posterior σ (daily)",
             icon=icon("wave-square"), color="purple")
  })
  output$vbox_accept <- renderValueBox({
    r <- results()
    valueBox(sprintf("%.1f%%", r$mcmc$accept_rate * 100), "MCMC Acceptance Rate",
             icon=icon("check-circle"), color="teal")
  })
  output$overview_price <- renderPlotly({
    r <- results()
    df <- r$df
    plot_ly(df, x=~date, y=~price, type="scatter", mode="lines",
            line=list(color="#3c8dbc", width=1.5),
            name="Asset Price") %>%
      layout(title="", xaxis=list(title="Date"), yaxis=list(title="Price"),
             plot_bgcolor="#fff", paper_bgcolor="#fff")
  })

  # ============ DATA TAB ============
  output$price_plot <- renderPlotly({
    r <- results(); df <- r$df
    plot_ly(df, x=~date, y=~price, type="scatter", mode="lines",
            line=list(color="#3c8dbc")) %>%
      layout(xaxis=list(title="Date"), yaxis=list(title="Price"))
  })
  output$return_dist <- renderPlotly({
    r <- results()
    rets <- r$ret_clean
    plot_ly(x=rets, type="histogram", nbinsx=50,
            marker=list(color="#3c8dbc", line=list(color="white", width=0.3))) %>%
      layout(xaxis=list(title="Log Return"), yaxis=list(title="Count"))
  })
  output$vol_plot <- renderPlotly({
    r <- results(); df <- r$df
    df2 <- df[!is.na(df$roll_vol), ]
    plot_ly(df2, x=~date, y=~roll_vol, type="scatter", mode="lines",
            line=list(color="#f39c12")) %>%
      layout(xaxis=list(title="Date"), yaxis=list(title="20-day Rolling Vol"))
  })
  output$returns_plot <- renderPlotly({
    r <- results(); df <- r$df
    df2 <- df[!is.na(df$log_return), ]
    plot_ly(df2, x=~date, y=~log_return, type="scatter", mode="lines",
            line=list(color="#00a65a", width=0.8)) %>%
      layout(xaxis=list(title="Date"), yaxis=list(title="Log Return"))
  })
  output$data_table <- renderDT({
    r <- results()
    df <- r$df[, c("date","price","returns","log_return","roll_vol","true_regime")]
    df <- df[!is.na(df$log_return), ]
    df[, 2:5] <- round(df[, 2:5], 6)
    datatable(df, options=list(pageLength=10, scrollX=TRUE))
  })

  # ============ HMM TAB ============
  output$regime_timeline <- renderPlotly({
    r <- results(); df <- r$df
    df2 <- df[!is.na(df$hmm_state), ]
    state_labels <- paste0("State ", 1:input$n_states)
    cols <- c("#e74c3c","#3498db","#2ecc71","#f39c12")[1:input$n_states]
    p <- plot_ly()
    for (k in 1:input$n_states) {
      sub <- df2[df2$hmm_state == k, ]
      p <- add_trace(p, data=sub, x=~date, y=~price, type="scatter", mode="lines+markers",
                     name=state_labels[k],
                     marker=list(color=cols[k], size=3),
                     line=list(color=cols[k], width=0))
    }
    p %>% layout(xaxis=list(title="Date"), yaxis=list(title="Price"),
                 legend=list(orientation="h"))
  })
  output$hmm_params <- renderTable({
    r <- results()
    data.frame(
      State    = paste0("S", 1:input$n_states),
      Mu_daily = round(r$hmm$mu, 6),
      Sigma_daily = round(r$hmm$sigma, 6),
      AIC      = round(r$hmm$AIC, 2),
      BIC      = round(r$hmm$BIC, 2)
    )
  })
  output$state_probs <- renderPlotly({
    r <- results(); df <- r$df
    df2 <- df[!is.na(df$hmm_state), ]
    cols <- c("#e74c3c","#3498db","#2ecc71","#f39c12")
    p <- plot_ly()
    for (k in 1:input$n_states) {
      col_name <- paste0("gamma_", k)
      if (col_name %in% names(df2)) {
        p <- add_trace(p, data=df2, x=~date, y=as.formula(paste0("~",col_name)),
                       type="scatter", mode="lines", fill="tozeroy",
                       name=paste0("State ", k),
                       line=list(color=cols[k], width=1),
                       fillcolor=paste0(cols[k], "55"))
      }
    }
    p %>% layout(xaxis=list(title="Date"), yaxis=list(title="Probability", range=c(0,1)),
                 barmode="stack")
  })
  output$trans_heatmap <- renderPlotly({
    r <- results()
    A <- r$hmm$transition
    K <- nrow(A)
    lbls <- paste0("S", 1:K)
    plot_ly(x=lbls, y=lbls, z=round(A, 3), type="heatmap",
            colorscale="Blues",
            text=matrix(round(A,3),K,K), texttemplate="%{text}") %>%
      layout(xaxis=list(title="To State"), yaxis=list(title="From State"))
  })
  output$regime_dist <- renderPlotly({
    r <- results(); df <- r$df
    df2 <- df[!is.na(df$hmm_state) & !is.na(df$log_return), ]
    cols <- c("#e74c3c","#3498db","#2ecc71","#f39c12")
    p <- plot_ly()
    for (k in 1:input$n_states) {
      sub <- df2[df2$hmm_state == k, "log_return"]
      p <- add_trace(p, x=sub, type="histogram", name=paste0("State ",k),
                     opacity=0.6, marker=list(color=cols[k]), nbinsx=40)
    }
    p %>% layout(barmode="overlay", xaxis=list(title="Log Return"), yaxis=list(title="Count"))
  })

  # ============ GBM TAB ============
  output$gbm_paths <- renderPlotly({
    r <- results()
    paths    <- r$gbm
    rspaths  <- r$rsgbm
    n_show   <- min(50, ncol(paths))
    t_axis   <- 0:(nrow(paths)-1)
    p <- plot_ly()
    for (i in 1:n_show) {
      p <- add_trace(p, x=t_axis, y=paths[,i], type="scatter", mode="lines",
                     line=list(color="rgba(52,152,219,0.15)", width=0.8),
                     showlegend=(i==1), name="Standard GBM")
    }
    for (i in 1:n_show) {
      p <- add_trace(p, x=t_axis, y=rspaths[,i], type="scatter", mode="lines",
                     line=list(color="rgba(231,76,60,0.15)", width=0.8),
                     showlegend=(i==1), name="RS-GBM")
    }
    # Mean paths
    p <- add_trace(p, x=t_axis, y=rowMeans(paths), type="scatter", mode="lines",
                   line=list(color="#2980b9", width=2.5), name="GBM Mean")
    p <- add_trace(p, x=t_axis, y=rowMeans(rspaths), type="scatter", mode="lines",
                   line=list(color="#c0392b", width=2.5), name="RS-GBM Mean")
    p %>% layout(xaxis=list(title="Trading Days"), yaxis=list(title="Price"),
                 legend=list(orientation="h"))
  })

  band_plot <- function(paths, title_str, col_fill, col_line) {
    t_axis <- 0:(nrow(paths)-1)
    q05 <- apply(paths, 1, quantile, 0.05)
    q25 <- apply(paths, 1, quantile, 0.25)
    q50 <- apply(paths, 1, quantile, 0.50)
    q75 <- apply(paths, 1, quantile, 0.75)
    q95 <- apply(paths, 1, quantile, 0.95)
    plot_ly(x=c(t_axis, rev(t_axis))) %>%
      add_trace(y=c(q05, rev(q95)), type="scatter", mode="lines", fill="toself",
                fillcolor=paste0(col_fill,"22"), line=list(color="transparent"),
                name="90% CI") %>%
      add_trace(x=t_axis, y=q25, type="scatter", mode="lines",
                line=list(color=paste0(col_fill,"88"), width=1), name="25th") %>%
      add_trace(x=t_axis, y=q75, type="scatter", mode="lines",
                line=list(color=paste0(col_fill,"88"), width=1), name="75th") %>%
      add_trace(x=t_axis, y=q50, type="scatter", mode="lines",
                line=list(color=col_line, width=2.5), name="Median") %>%
      layout(xaxis=list(title="Trading Days"), yaxis=list(title="Price"), showlegend=FALSE)
  }

  output$gbm_bands  <- renderPlotly({ band_plot(results()$gbm,   "GBM",   "#3498db","#2980b9") })
  output$rsgbm_bands <- renderPlotly({ band_plot(results()$rsgbm,"RS-GBM","#e74c3c","#c0392b") })

  # ============ MCMC TAB ============
  output$trace_mu <- renderPlotly({
    r <- results()
    plot_ly(y=r$mcmc$mu_chain, type="scatter", mode="lines",
            line=list(color="#3498db", width=0.7)) %>%
      layout(xaxis=list(title="Iteration"), yaxis=list(title="μ"))
  })
  output$trace_sigma <- renderPlotly({
    r <- results()
    plot_ly(y=r$mcmc$sig_chain, type="scatter", mode="lines",
            line=list(color="#e74c3c", width=0.7)) %>%
      layout(xaxis=list(title="Iteration"), yaxis=list(title="σ"))
  })
  output$post_mu <- renderPlotly({
    r <- results()
    plot_ly(x=r$mcmc$mu_post, type="histogram", nbinsx=60,
            marker=list(color="#3498db")) %>%
      layout(xaxis=list(title="μ"), yaxis=list(title="Count"))
  })
  output$post_sigma <- renderPlotly({
    r <- results()
    plot_ly(x=r$mcmc$sig_post, type="histogram", nbinsx=60,
            marker=list(color="#e74c3c")) %>%
      layout(xaxis=list(title="σ"), yaxis=list(title="Count"))
  })
  output$joint_post <- renderPlotly({
    r <- results()
    plot_ly(x=r$mcmc$mu_post, y=r$mcmc$sig_post, type="scatter", mode="markers",
            marker=list(color="#8e44ad", size=2, opacity=0.3)) %>%
      layout(xaxis=list(title="μ"), yaxis=list(title="σ"))
  })
  output$mcmc_diag <- renderTable({
    r <- results()
    data.frame(
      Metric = c("μ Posterior Mean","μ Posterior SD","μ 95% CI Low","μ 95% CI High",
                 "σ Posterior Mean","σ Posterior SD","σ 95% CI Low","σ 95% CI High",
                 "Acceptance Rate","ESS (μ)","ESS (σ)"),
      Value  = round(c(r$mcmc$mu_mean, r$mcmc$mu_sd,
                       r$mcmc$mu_ci[1], r$mcmc$mu_ci[2],
                       r$mcmc$sig_mean, r$mcmc$sig_sd,
                       r$mcmc$sig_ci[1], r$mcmc$sig_ci[2],
                       r$mcmc$accept_rate,
                       r$mcmc$ess_mu, r$mcmc$ess_sig), 6)
    )
  })

  # ============ RISK TAB ============
  output$rbox_var    <- renderValueBox({
    r <- results()
    valueBox(sprintf("%.2f%%", r$risk$VaR*100), paste0("VaR (",round(input$confidence*100),"%)"),
             icon=icon("exclamation-triangle"), color="red")
  })
  output$rbox_cvar   <- renderValueBox({
    r <- results()
    valueBox(sprintf("%.2f%%", r$risk$CVaR*100), "Conditional VaR (CVaR)",
             icon=icon("skull-crossbones"), color="maroon")
  })
  output$rbox_sharpe <- renderValueBox({
    r <- results()
    valueBox(sprintf("%.3f", r$risk$Sharpe), "Sharpe Ratio",
             icon=icon("star"), color="green")
  })
  output$rbox_maxdd  <- renderValueBox({
    r <- results()
    valueBox(sprintf("%.2f%%", r$risk$MaxDrawdown*100), "Avg Max Drawdown",
             icon=icon("arrow-down"), color="orange")
  })
  output$rbox_prob_loss <- renderValueBox({
    r <- results()
    valueBox(sprintf("%.1f%%", r$risk$ProbLoss*100), "Probability of Loss",
             icon=icon("times-circle"), color="yellow")
  })
  output$rbox_prob_gain <- renderValueBox({
    r <- results()
    valueBox(sprintf("%.1f%%", r$risk$ProbGain10*100), "P(Return > 10%)",
             icon=icon("check-circle"), color="teal")
  })
  output$var_plot <- renderPlotly({
    r <- results()
    rets <- r$risk$returns_mc
    var_v <- r$risk$VaR
    plot_ly(x=rets, type="histogram", nbinsx=80,
            marker=list(color=ifelse(rets < var_v, "#e74c3c", "#3498db") |>
                          (\(x) rep("#3498db", length(rets)))(),
                        line=list(width=0))) %>%
      add_segments(x=var_v, xend=var_v, y=0, yend=100,
                   line=list(color="red", width=2, dash="dash"),
                   name=paste0("VaR (",round(input$confidence*100),"%)")) %>%
      layout(xaxis=list(title="Return"), yaxis=list(title="Count"),
             showlegend=TRUE)
  })
  output$final_dist <- renderPlotly({
    r <- results()
    fp_gbm  <- r$risk$final_prices
    fp_rs   <- r$risk_rs$final_prices
    plot_ly() %>%
      add_trace(x=fp_gbm, type="histogram", nbinsx=60,
                name="Standard GBM", opacity=0.6,
                marker=list(color="#3498db")) %>%
      add_trace(x=fp_rs,  type="histogram", nbinsx=60,
                name="RS-GBM", opacity=0.6,
                marker=list(color="#e74c3c")) %>%
      layout(barmode="overlay",
             xaxis=list(title="Final Price"), yaxis=list(title="Count"))
  })
  output$risk_table <- renderTable({
    r <- results()
    data.frame(
      Metric = c("VaR","CVaR","Sharpe","Max Drawdown","P(Loss)","P(Gain>10%)","Mean Return","Std Return"),
      GBM    = round(c(r$risk$VaR, r$risk$CVaR, r$risk$Sharpe,
                       r$risk$MaxDrawdown, r$risk$ProbLoss, r$risk$ProbGain10,
                       r$risk$MeanReturn, r$risk$StdReturn), 4),
      RS_GBM = round(c(r$risk_rs$VaR, r$risk_rs$CVaR, r$risk_rs$Sharpe,
                       r$risk_rs$MaxDrawdown, r$risk_rs$ProbLoss, r$risk_rs$ProbGain10,
                       r$risk_rs$MeanReturn, r$risk_rs$StdReturn), 4)
    )
  })

  # ============ DIAGNOSTICS TAB ============
  acf_plot <- function(chain, col, xlab_str) {
    acf_vals <- acf(chain, plot=FALSE, lag.max=50)
    plot_ly(x=acf_vals$lag[-1], y=acf_vals$acf[-1], type="bar",
            marker=list(color=col)) %>%
      add_segments(x=0, xend=50, y=1.96/sqrt(length(chain)),
                   yend=1.96/sqrt(length(chain)),
                   line=list(color="blue", dash="dash")) %>%
      add_segments(x=0, xend=50, y=-1.96/sqrt(length(chain)),
                   yend=-1.96/sqrt(length(chain)),
                   line=list(color="blue", dash="dash")) %>%
      layout(xaxis=list(title="Lag"), yaxis=list(title="ACF", range=c(-0.3,1)))
  }
  output$acf_mu  <- renderPlotly({ acf_plot(results()$mcmc$mu_post,  "#3498db","Lag") })
  output$acf_sig <- renderPlotly({ acf_plot(results()$mcmc$sig_post, "#e74c3c","Lag") })

  output$running_mu <- renderPlotly({
    r <- results()
    chain <- r$mcmc$mu_post
    cum_mean <- cumsum(chain) / seq_along(chain)
    plot_ly(x=seq_along(cum_mean), y=cum_mean, type="scatter", mode="lines",
            line=list(color="#3498db")) %>%
      add_segments(x=1, xend=length(cum_mean), y=r$mcmc$mu_mean, yend=r$mcmc$mu_mean,
                   line=list(color="red", dash="dash")) %>%
      layout(xaxis=list(title="Post-burn-in Iteration"), yaxis=list(title="Running Mean μ"))
  })
  output$running_sig <- renderPlotly({
    r <- results()
    chain <- r$mcmc$sig_post
    cum_mean <- cumsum(chain) / seq_along(chain)
    plot_ly(x=seq_along(cum_mean), y=cum_mean, type="scatter", mode="lines",
            line=list(color="#e74c3c")) %>%
      add_segments(x=1, xend=length(cum_mean), y=r$mcmc$sig_mean, yend=r$mcmc$sig_mean,
                   line=list(color="blue", dash="dash")) %>%
      layout(xaxis=list(title="Post-burn-in Iteration"), yaxis=list(title="Running Mean σ"))
  })
  output$eval_table <- renderTable({
    r <- results()
    data.frame(
      Metric = c("HMM Log-Likelihood","HMM AIC","HMM BIC",
                 "HMM n_states","HMM Iterations",
                 "MCMC Accept Rate","MCMC ESS (μ)","MCMC ESS (σ)",
                 "μ Posterior Mean","σ Posterior Mean",
                 "GBM VaR","GBM CVaR","GBM Sharpe"),
      Value  = round(c(r$hmm$log_lik, r$hmm$AIC, r$hmm$BIC,
                       input$n_states, r$hmm$n_iter,
                       r$mcmc$accept_rate, r$mcmc$ess_mu, r$mcmc$ess_sig,
                       r$mcmc$mu_mean, r$mcmc$sig_mean,
                       r$risk$VaR, r$risk$CVaR, r$risk$Sharpe), 5)
    )
  })
}

shinyApp(ui = ui, server = server)
