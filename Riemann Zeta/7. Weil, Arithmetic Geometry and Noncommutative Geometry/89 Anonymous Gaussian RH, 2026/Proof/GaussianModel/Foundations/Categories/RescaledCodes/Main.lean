import GaussianModel.Foundations.Categories.RescaledCodes.Codes
import GaussianModel.Foundations.Categories.RescaledCodes.Kernels
import GaussianModel.Foundations.Assembly.RiemannHypothesis

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Statement Bridge
variable {Z : Flow} {F : Family Z}

theorem Family.le_height {L : Lin} [World L] {P} {τ : Twists F.C P} {δ} {φ : Chart L F.W} (r : Realizes τ δ φ) :
    (∃ c > 0, ∀ z X, Bdl X → dist X (φ (auxiliaryTransform (F.A z))) < c → c * Z.exp z ≤ ht X) →
      ∃ c > 0, ∀ z X, IsSubbundle X → distance X (F.A z) < c → c * Z.exp z ≤ Statement.height X :=
  .imp fun _ h => ⟨h.1, fun z X x l => by
    simpa only [r.ht_eq (subbundle_iff.1 x), size_ofSubobject] using! h.2 z _ (r.bdl (auxiliaryTransform X)) (by rwa [dist_chart_ofSubobject])⟩

theorem Family.isAnyCode {π : Primes Z} {τ : Twists F.C π.P} (h : IsCode π τ F.A) : F.IsAnyCode π.toAny τ ∧ F.Homogeneous := by
  obtain ⟨L, _, c, φ, r, e, -⟩ := exists_code h
  exact ⟨⟨h.rank_one, h.subbundle, fun z => by simpa only [e, φ.rk_eq, size_ofSubobject] using c.rk_eq z 1, h.continuous, h.height_le, h.congruent,
    F.le_height r (by simpa only [e] using c.le_ht)⟩, fun z z' u => by simpa only [e, dist_chart_ofSubobject] using c.dist_mul z z' u⟩

theorem codesAreAny : CodesAreAny := fun _ _ F _ h => ⟨_, _, (F.isAnyCode h).1⟩

theorem Family.isCode_limit (G : F.RescaledLimit) {π : Primes Z} {τ τ'} (code : IsCode π τ F.A) (t : G.Λ.TwistsTo (fun _ => τ) τ') :
    IsCode π τ' G.A ∧ (IsLipschitz π τ F.A → IsLipschitz π τ' G.A) ∧ (IsFaithful F.A → IsFaithful G.A) := by
  obtain ⟨h, same⟩ := F.isAnyCode code
  have eq z z' : G.A z = G.A z' ↔ F.A z = F.A z' := by
    rw [subbundle_eq_iff (G.subbundle z) (G.subbundle z'), subbundle_eq_iff (h.subbundle z) (h.subbundle z'), same.limit G G.to_A]
  exact ⟨⟨G.constant, (h.spectator_strict_copies G).rank, G.subbundle, h.continuous_limit G, h.height_limit G,
    fun ε e => (h.congruent ε e).imp fun _ k => ⟨k.1, k.2.mono fun _ => h.congruent_limit G t k.1⟩, by simpa only [ne_eq, eq] using code.exists_ne⟩,
    .imp fun _ l d p => (l d p).mono fun _ l z j n => h.congruent_limit G t p (l · j n) z, fun f u p e => f u p fun z => (eq ..).1 (e z)⟩

variable (hc : CompletionsExist)
include hc

theorem limitsAreLinear : LimitsAreLinear := fun Z π F τ G h => by
  choose! d con using h.congruent
  obtain ⟨_, -, _, H, k⟩ := h.exists_meshes G hc con
  exact ⟨_, _, H.K, _, _, h.linear G _ (k (0 : ℝ)).choose⟩

theorem limitsAreCodes : LimitsAreCodes := fun Z F G => by
  have any π τ (h : F.IsAnyCode π τ) : ∃ τ', G.Λ.TwistsTo (fun _ => τ) τ' ∧ G.family.IsAnyCode π τ' := by
    choose! d con using h.congruent
    obtain ⟨_, -, _, H, k⟩ := h.exists_meshes G hc con
    exact ⟨_, H.twistsTo, (h.spectator_strict_copies G).rank, G.subbundle, fun z => (h.rank_limit G (G.to_A z)).trans (h.rank_limit G (G.to_A 1)).symm,
      h.continuous_limit G, h.height_limit G, fun ε e => ⟨_, (con ε e).1, (con ε e).2.mono fun _ => h.congruent_limit G H.twistsTo (con ε e).1⟩,
      G.family.le_height (H.realizes ..) (k (0 : ℝ)).choose.le_ht⟩
  exact ⟨any, fun π τ code => (any _ _ (F.isAnyCode code).1).imp fun _ t => ⟨t.1, F.isCode_limit G code t.1⟩⟩

theorem limitsHaveTestObjects_holds : LimitsHaveTestObjects := fun Z _ π F τ G lie ind code ⟨C, lip⟩ f => by
  obtain ⟨h, same⟩ := F.isAnyCode code
  obtain ⟨a, a0, _, H, k⟩ := h.exists_meshes G hc (d := (· / max C 1)) fun ε e => ⟨by positivity, (lip (ε / max C 1) (by positivity)).mono fun p l z =>
    (pow_one (π.cls p) ▸ l z 1 le_rfl).trans (by rw [mul_div, div_le_iff₀' (by positivity)]; gcongr; simp)⟩
  let _ := H.world
  refine ⟨_, _, H.K, _, _, h.linear G _ (k (0 : ℝ)).choose, fun R => ?_⟩
  obtain ⟨code', lip', f'⟩ := F.isCode_limit G code H.twistsTo
  obtain ⟨M, depth, equal⟩ := k R.site
  exact R.kernels lie ind (H.realizes R.site R.spec) code' (lip' ⟨C, lip⟩) (f' f) (fun _ => rfl) M (equal same)
    ⟨max C 1 / a, by positivity, fun ε => by rw [depth]; field_simp⟩

end GaussianFoundations.Cat
