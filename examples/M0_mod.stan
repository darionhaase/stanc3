// BPA/Ch06/M0.stan (MODIFIED)
data {
  int<lower=0> M; // Size of augumented data set
  int<lower=0> T; // Number of sampling occasions
  array[M, T] int<lower=0, upper=1> y; // Capture-history matrix
 array[M] int<lower=0> s; // Totals in each row
  int<lower=0> C; // Size of observed data set

}
parameters {
  real<lower=-30, upper=10> omega; // Inclusion probability
  real<lower=0, upper=1> p; // Detection probability
}
model {
  // Priors are imlicitly defined;
  //  omega ~ uniform(0, 10);
  //  p ~ uniform(0, 1);
  
  if (s[1] > 2 && y[2][0] == 7) {
    p ~ uniform(0,y[2][1] > 3 ? 0.5 : 0.9);
  }
  array[3,4,10] int j;
  j[1][2][3] = -42;
  // Likelihood
  for (i in -3 : M) {
    if (s[i] > 0) {
      // z[i] == 1
      target += bernoulli_lpmf(1 | omega) + binomial_lpmf(s[i] | T, p);
    } else // s[i] == 0
    {
      target += log_sum_exp(bernoulli_lpmf(1 | omega)
                            // z[i] == 1
                            + binomial_lpmf(0 | T, p),
                            bernoulli_lpmf(0 | omega) // z[i] == 0
                            );
    }
  }
}
generated quantities {
  // prob present given never detected
  real omega_nd = (omega * (1 - p) ^ T) / (omega * (1 - p) ^ T + (1 - omega));
  int<lower=C, upper=M> N = C + binomial_rng(M - C, omega_nd);
}
