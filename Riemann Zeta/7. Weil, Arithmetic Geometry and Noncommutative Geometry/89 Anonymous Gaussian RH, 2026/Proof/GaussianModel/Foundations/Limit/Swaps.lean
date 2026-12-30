-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.FactorExchange
import GaussianModel.Foundations.Limit.StrictConstants

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub Equiv
variable {ι : Type} [Finite ι] {K : Lin} {G : K.Sub (Unit ⊕ Unit)} {X Y : K.Sub ι}

namespace Limit

/-- In the treatment of swaps, `each` denotes `inter fun i => G.comap (.pull (Sum.map (fun _ => i) fun _ => i))`. -/
def each (ι : Type) [Finite ι] (G : K.Sub (Unit ⊕ Unit)) : K.Sub (ι ⊕ ι) := inter fun i => G.comap (.pull (Sum.map (fun _ => i) fun _ => i))

/-- Conditions for swaps with fields including `source`, `target`, `functional`, `injective`. See `Limit.carries_iff`. -/
structure Carries (G : K.Sub (Unit ⊕ Unit)) (X Y : K.Sub ι) : Prop where
  source : G.map .fst = ⊤
  target : G.map .snd = ⊤
  functional : G ⊓ ker .fst = ⊥
  injective : G ⊓ ker .snd = ⊥
  takes : each ι G ⊓ X.comap .fst = each ι G ⊓ Y.comap .snd

theorem carries_iff : Carries G X Y ↔
    ∃ θ : K.M ≃+ K.M, (∀ x, x ∈ G ↔ x (.inr ()) = θ (x (.inl ()))) ∧ ∀ x, x ∈ X ↔ (fun i => θ (x i)) ∈ Y := by
  refine ⟨fun h => ?_, fun ⟨θ, g, e⟩ => ⟨top_unique fun x _ => ⟨Sum.elim x (θ ∘ x), (g _).2 rfl, by simp⟩,
    top_unique fun x _ => ⟨Sum.elim (θ.symm ∘ x) x, (g _).2 (by simp), by simp⟩, ?_, ?_, ?_⟩⟩
  · have key a : ∃ x ∈ G, x (.inl ()) = a := by simpa [funext_iff, Unique.forall_iff] using h.source.ge (mem_top (x := fun _ => a))
    choose f m e using key
    have u {x y} (a : x ∈ G) (b : y ∈ G) (e : x (.inl ()) = y (.inl ())) : x = y :=
      sub_eq_zero.1 (h.functional.le ⟨sub_mem (H := G) a b, by simp [e]⟩)
    have v {x y} (a : x ∈ G) (b : y ∈ G) (e : x (.inr ()) = y (.inr ())) : x = y :=
      sub_eq_zero.1 (h.injective.le ⟨sub_mem (H := G) a b, by simp [e]⟩)
    have g x : x ∈ G ↔ x (.inr ()) = f (x (.inl ())) (.inr ()) :=
      ⟨fun a => congrFun (u a (m _) (e _).symm) _, fun a => by convert m (x (.inl ())); ext (_ | _) <;> simp [a, e]⟩
    refine ⟨.mk' (.ofBijective (f · (.inr ())) ⟨fun a b k => by rw [← e a, v (m a) (m b) k, e], fun a => ?_⟩)
      fun a b => congrFun (u (m (a + b)) (add_mem (m a) (m b)) (by simp [e])) _, g, fun x => ?_⟩
    · obtain ⟨x, k, rfl⟩ : ∃ x ∈ G, x (.inr ()) = a := by simpa [funext_iff, Unique.forall_iff] using h.target.ge (mem_top (x := fun _ => a))
      exact ⟨_, ((g x).1 k).symm⟩
    · change _ ↔ (fun i => f (x i) (.inr ())) ∈ Y
      simpa [each, g] using SetLike.ext_iff.1 h.takes (Sum.elim x fun i => f (x i) (.inr ()))
  · ext x; simp +contextual [g, funext_iff, Unique.forall_iff, iff_def]
  · ext x; simp +contextual [g, funext_iff, Unique.forall_iff, iff_def]
  · ext x; simp +contextual [each, g, e]

end Limit
open Limit

/-- Predicate for swaps used in `Class.ExactSwaps.mono`, `Class.ExactSwaps.hasSwaps`. -/
def Class.ExactSwaps [Sited K] (P : Class K) : Prop := ∀ (g : Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) →
  ∀ {ι : Type} [Finite ι] (X : K.Sub ι), ∃ G, P G ∧ On Rᶜ G ∧ Carries G X (perm g X)

theorem Class.ExactSwaps.mono [Sited K] {P Q : Class K} (h : P.ExactSwaps) (l : P ≤ Q) : Q.ExactSwaps :=
  fun g R r f _ _ X => (h g R r f X).imp fun _ h => ⟨l h.1, h.2⟩

theorem Class.ExactSwaps.hasSwaps [Sited K] {P : Class K} (h : P.ExactSwaps) : P.HasSwaps := fun g R r f _ _ X ε e =>
  let ⟨G, p, o, h⟩ := h g R r f X
  let ⟨θ, a, b⟩ := carries_iff.1 h
  ⟨θ, G, _, p, o, a, b, by simpa⟩

namespace EquivariantLimit
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} [∀ n, Sited (L n)] [∀ n, Degrees (L n)] [∀ n, Invariant (L n)]
  [Sited K] [Degrees K] (Λ : EquivariantLimit 𝒰 L c K) [Λ.Diagonal] (h : ∀ n, (Neutral : Class (L n)).HasSwaps)
include h

theorem exactSwaps : Λ.Strict.ExactSwaps := fun g R r f ι _ A => by
  obtain ⟨X, x⟩ := Λ.exists_to A
  have := Diagonal.unbounded Λ.toLimit
  obtain ⟨ε, p, e, -⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
  choose θ G Y b o u v d using fun n => h n g R r f (X n) _ (p n)
  have y : Λ.To Y (perm g A) := (Λ.to_perm g x).congr_dist (squeeze_zero (by simp) (fun n => (d n).le) e)
  obtain ⟨T, t, l, x', y'⟩ := Site.exists_large ((Site.eventually_subset r).and <| (Λ.eventually_perm A).and (Λ.eventually_perm (perm g A)))
  obtain ⟨k, H, q, t⟩ := Λ.exists_lim_perm (X := G) (.of_ht_le (C := 0) (.of_forall fun n => ⟨(b n).1, by simp [(b n).2]⟩)) t
  have s n := carries_iff.2 ⟨θ n, u n, v n⟩
  have eq {ι : Type} [Finite ι] {X Y} {A B : K.Sub ι} (x : Λ.To X A) (y : Λ.To Y B) (e : ∀ n, X n = Y n) := (x.congr (.of_forall e)).unique y
  refine ⟨H, ⟨_, t, by simpa using b⟩, Λ.on_of_to t fun n => on_perm.2 (On.mono (o n) fun s m e => m ?_),
    eq (t.map _) Λ.to_top fun n => by simpa using congrArg (perm (k n) ·) (s n).source,
    eq (t.map _) Λ.to_top fun n => by simpa using congrArg (perm (k n) ·) (s n).target,
    eq (t.inf (Λ.to_bot.comap _)) Λ.to_bot fun n => by simpa using congrArg (perm (k n) ·) (s n).functional,
    eq (t.inf (Λ.to_bot.comap _)) Λ.to_bot fun n => by simpa using congrArg (perm (k n) ·) (s n).injective,
    eq (.inf (.inter fun _ => t.comap _) ((x' x q).comap _)) (.inf (.inter fun _ => t.comap _) ((y' y q).comap _)) fun n => by
      simpa [each] using congrArg (perm (k n) ·) (s n).takes⟩
  rwa [← (k n).injective (q n _ (l e))]

theorem hasSwaps_strict : Λ.Strict.HasSwaps := (Λ.exactSwaps h).hasSwaps

include Λ in
theorem hasSwaps_neutral : (Neutral : Class K).HasSwaps := ((Λ.exactSwaps h).mono Λ.strict_le).hasSwaps

end EquivariantLimit
end GaussianFoundations
