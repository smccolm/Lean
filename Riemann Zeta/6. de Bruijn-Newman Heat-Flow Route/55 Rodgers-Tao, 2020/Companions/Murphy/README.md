# Murphy’s negative-time nonreal-zero theorem

The theorem `dbn_newman` proves that for every real time less than zero there is a nonreal zero of `DBN.H`. These are the original local source files in its import chain at the [Arda tag used by Murphy’s publication](https://github.com/DrMurphyIsIn/Arda/tree/c1b2a013b51f83aa43c07d20c98fcd20e3423391/telperion/examples/dbn/lean). The Lake entry point selects this theorem. The toolchain and dependency lock are pinned upstream. In DBNGaussConv.lean two ring calls use Lean’s suggested ring_nf normalizer to eliminate tactic suggestions.

Run `lake exe cache get`, `lake build` and `lake env lean Audit.lean`. The source archive for the publication is linked in the parent node.
