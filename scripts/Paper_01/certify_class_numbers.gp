\\ certify_class_numbers.gp -- Paper 01
\\
\\ Class numbers h(D_k) of Q(sqrt(D_k)) for the prime values D_k = P_k^2 - 2,
\\ each with an explicit epistemic status:
\\
\\   [P]    unconditional: bnfinit + bnfcertify (removes GRH; feasible only for
\\          small discriminants, cost grows like sqrt(|disc|));
\\   [ERH]  quadclassunit with PARI's default c2, which the PARI/GP 2.15
\\          manual documents as provably correct under GRH (Bach's bound
\\          c2 = 6). The hypothesis used by Bach's theorem is GRH for the
\\          Hecke L-functions of the class group characters of K. Their
\\          product is the Dedekind zeta function of the Hilbert class field H
\\          of K, so this is the same as RH for zeta_H; H is totally real
\\          (unramified at the infinite places).
\\
\\ Usage:   gp -q certify_class_numbers.gp > certify_class_numbers.log
\\ Tested:  PARI/GP 2.15.4.  Requires PARI >= 2.13 for the GRH-correct default.
\\
\\ Parameters (edit below):
\\   KMAX         scan 1 <= k <= KMAX for prime D_k (KMAX = 60 reproduces the
\\                shipped log; k = 83, disc with 64 digits, did not finish)
\\   DIGITS_ERH   skip quadclassunit above this many digits of disc
\\   DIGITS_CERT  run bnfcertify only up to this many digits of disc

default(parisizemax, 8*10^9);
KMAX = 60;
DIGITS_ERH = 70;
DIGITS_CERT = 12;

\\ Values already published in the existing log proof_and_logs/Paper_01/quadclassunit.log
\\ (produced by scripts/Paper_01/quadclassunit.py); cross-checked below.
published = Map([3,1; 5,3; 7,15; 27,126267753; 31,5445557965; 39,4428702729389]);

P(k) = ([2,1;1,0]^k)[2,1];
D(k) = P(k)^2 - 2;

print("PARI/GP version ", version());
ks = select(k -> ispseudoprime(D(k)), [1..KMAX]);
print("k <= ", KMAX, " with D_k (pseudo)prime: ", ks);
print("");
{
for (i = 1, #ks,
  my(k = ks[i], d = D(k), df = quaddisc(d), nd = #Str(df), h, st, t = getwalltime(), pub);
  if (nd > DIGITS_ERH,
    print("k=", k, "  disc has ", nd, " digits: SKIPPED (raise DIGITS_ERH)"); next);
  if (nd <= DIGITS_CERT,
    my(b = bnfinit(x^2 - d, 1));
    if (bnfcertify(b) != 1, error("bnfcertify failed at k=", k));
    h = b.no; st = "[P]  bnfcertify",
  \\ else
    h = quadclassunit(df).no; st = "[ERH] quadclassunit (Bach)");
  pub = if (mapisdefined(published, k), mapget(published, k), "-");
  if (pub != "-" && pub != h, error("mismatch with published log at k=", k));
  print("k=", k, "  digits(disc)=", nd, "  h=", h, "  status=", st,
        "  published=", pub, "  ", getwalltime() - t, " ms"));
}
quit();
