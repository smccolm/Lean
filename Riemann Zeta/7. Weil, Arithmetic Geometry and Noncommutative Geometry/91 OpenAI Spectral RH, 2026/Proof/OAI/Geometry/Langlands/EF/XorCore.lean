-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.DSLCore

/-!
# Symmetric (lane/xor-replicated) trivalent tensors

In support of the Euclidean-flat existence argument, a tensor may be exhibited
as a trivalent network on a *finite cover*. We express this via a sparse
formula with inputs read after shifts in a group of lanes. Pure integer
tensor identities.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

variable {L : Type} [AddGroup L] [Finite L]
variable {α β : Type} [Bits α] [Bits β]

/-- Trivalent volume per lane. `H` hidden bits, `V` factors; each replica
has access to all lanes' bits, shifted uniformly for this replica. -/
def XV (n : ℕ) (T : (L → α) → ℤ) : Prop :=
  ∃ (H : Type) (_ : Bits H) (V : Type) (_ : Finite V) (F : V → Factor (L → α × H)),
    width H + Nat.card V ≤ n ∧ ∀ x, T x =
      ∑ᶠ h : L → H, ∏ᶠ l : L, ∏ᶠ v, (F v).eval (fun j => (x (l+j), h (l+j)))

/-- Lane functional substitution: contracts against any trivalent
test at additional volume at most `n`. -/
structure XC (n : ℕ) (f : (L → α) → (L → β)) : Prop where
  run : ∀ {γ : Type} [Bits γ] {m : ℕ} {T : (L → γ × β) → ℤ}, XV m T →
    XV (m+n) (fun x : L → γ × α => T (fun i => ((x i).1, f (fun j => (x j).2) i)))

namespace XGraph

/-- Local port indices. -/
abbrev Stub := Fin 4

end XGraph

open XGraph in
/-- The physical presentation by local trivalent-type (bounded-degree)
tensors on a regular graph cover. The incoming stub `e` reads outgoing
stub `perm e` shifted by `mask e`. Local table arguments pin bit
(default false), out bits, in bits. -/
structure XGraph (L I : Type) where
  /-- Field of `XGraph` with type `Type`. See `EF.cable`, `EF.XV.graph`. -/
  V : Type
  [finite : Finite V]
  /-- Field of `XGraph` with type `Equiv.Perm (V × Stub)`. See `EF.Shrink.Seed.Setup.from_wire`, `EF.XGraph.weight`. -/
  perm : Equiv.Perm (V × Stub)
  /-- Field of `XGraph` with type `V × Stub → L`. See `EF.Shrink.Seed.Setup.from_wire`, `EF.XGraph.weight`. -/
  mask : V × Stub → L
  /-- Field of `XGraph` with type `I ↪ V`. See `EF.XGraph.atPin`, `EF.Shrink.Seed.Setup.pin`. -/
  pin : I ↪ V
  /-- Field of `XGraph` with type `V → Bool → (Stub → Bool) → (Stub → Bool) → ℤ`. See `EF.XGraph.weight`, `EF.Shrink.Seed.Setup.label`. -/
  table : V → Bool → (Stub → Bool) → (Stub → Bool) → ℤ
  small (v b o i) : (table v b o i).natAbs ≤ 1

attribute [instance] XGraph.finite

namespace XGraph

variable {I : Type} (G : XGraph L I)

/-- Extend by false at vertices without a pin. -/
def atPin (x : I → Bool) : G.V → Bool :=
  Function.extend G.pin x (fun _ => false)

/-- Local evaluation against outgoing assignment `s`. -/
def weight (x : L → I → Bool) (s : L → G.V × Stub → Bool)
    (l : L) (v : G.V) : ℤ :=
  G.table v (G.atPin (x l) v) (fun i => s l (v,i))
    (fun i => s (l + G.mask (v,i)) (G.perm (v,i)))

/-- Graph tensor with free pin arguments. -/
def eval (x : L → I → Bool) : ℤ :=
  ∑ᶠ s : L → G.V × Stub → Bool, ∏ᶠ l : L, ∏ᶠ v : G.V, G.weight x s l v

end XGraph

end OAI.Geometry.Langlands.EF
