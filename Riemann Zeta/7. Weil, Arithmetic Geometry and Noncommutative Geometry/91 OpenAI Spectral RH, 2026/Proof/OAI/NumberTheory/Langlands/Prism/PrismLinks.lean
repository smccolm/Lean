-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Prism.Prism
public import OAI.NumberTheory.Langlands.BT.Dimmer
public import OAI.NumberTheory.Langlands.BTLimit

/-!
# Compatibility of prisms with a dimmer or a rank limit

The rectangle tests suffice.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Prism

/-- In prism links, `Dims` denotes `∀ w v, d.emb w (Q.rect w v) = P.rect w (e v)`. See `Prism.Dims.rk_eq`, `Prism.Dims.charge`. -/
def Dims {L M X Y : Type*}
    [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M]
    [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
    {o : X} {p : Y}
    (P : Prism L o) (Q : Prism M p) (e : M → L) (d : BT.Dimmer o p) : Prop :=
  ∀ w v, d.emb w (Q.rect w v) = P.rect w (e v)

/-- In prism links, `Limits` denotes `∀ w v, T.win w (fun i => (P i).rect w (v i)) = Q.rect w (R v)`. See `Prism.Limits.claim`, `Prism.Limits.forecast`. -/
def Limits {I : Type*} {U : UFrame I} {c : I → ℝ}
    {L : I → Type*} {M : Type*} {X : I → Type*} {Y : Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [CompleteLattice M] [Ranked M]
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
    [Lattice Y] [Ranked Y] [BT Y] {o : ∀ i, X i} {p : Y}
    (P : ∀ i, Prism (L i) (o i)) (Q : Prism M p) (R : RankLimit U L c M)
    (T : BTLimit U o c p) : Prop :=
  ∀ w v, T.win w (fun i => (P i).rect w (v i)) = Q.rect w (R v)

end OAI.NumberTheory.Langlands.Prism
