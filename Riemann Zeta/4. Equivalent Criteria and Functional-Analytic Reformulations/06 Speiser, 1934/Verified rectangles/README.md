# Two rectangles on which the zeta derivative is nonzero

For real part between 1/4 and 1/4 + 1/4096, the imaginary part can range from 4 to 4 + 1/4096, or from −4 − 1/4096 to −4. Both rectangles include their boundary. The two fixed-point enclosures use Lean kernel reduction. The analytic soundness theorem converts each into nonvanishing of the derivative of the Riemann zeta function.

Run `lake build` and `lake env lean SpeiserRectangles.lean` from this folder. The package uses Lean 4.36.0 and the upstream Mathlib revision. The seven upstream computation and soundness modules come from [senamakel/speiser-rh at the recorded revision](https://github.com/senamakel/speiser-rh/tree/70c11f69b47d). The adaptations of December 7, 2026 use explicit module exports and simplify a redundant tactic sequence. The two checked cells and their analytic consequences are local additions. The upstream license accompanies the source.
