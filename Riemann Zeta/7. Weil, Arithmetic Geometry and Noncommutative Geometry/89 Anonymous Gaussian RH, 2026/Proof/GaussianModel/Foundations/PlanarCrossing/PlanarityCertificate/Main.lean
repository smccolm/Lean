-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.PlanarityCertificate.Soundness
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Classical

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

/-- `Bool → Mark`, as used in `Seed.PlanarityCertificateLabels.exists_valid`, `Seed.PlanarityCertificateLabels.Valid`. -/
abbrev Label := Bool → Mark

/-- `d.1.elim m id d.2`, as used in `Seed.PlanarityCertificateLabels.Valid`. -/
def markOf (m : ℕ → Bool → Mark) (d : Port (ℕ ⊕ Label)) : Mark := d.1.elim m id d.2

/-- Predicate for planarity certificate used in `Seed.PlanarityCertificateLabels.exists_valid`. -/
def Valid (b B : ℕ) (v : List (Port (ℕ ⊕ Label))) : Prop :=
  v.Nodup ∧ v.length ≤ 3 ∧ Locally b B (markOf fun _ _ => ⟨0, false, 0, 0, 0⟩) v

lemma exists_valid {b B Y : ℕ} (hb : b ≤ Y) (hB : B ≤ Y) (hY : 2 ≤ Y) :
    ∃ N : Finset (List (Port (ℕ ⊕ Label))), N.card ≤ Y ^ 38 ∧ ∀ v, v ∈ N ↔ Valid b B v := by
  let mk (c : Fin Y × Bool × Fin Y × Fin Y × Fin Y) : Mark := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
  have hmk (m : Mark) (h : m.Small b B) : ∃ c, mk c = m :=
    ⟨(⟨_, h.1.trans_le hB⟩, m.up, ⟨_, h.2.1.trans_le hB⟩, ⟨_, h.2.2.1.trans_le hB⟩, ⟨_, h.2.2.2.trans_le hb⟩), rfl⟩
  obtain ⟨C, _, _, pt, hC, hpt⟩ : ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C) (pt : C → Port (ℕ ⊕ Label)),
      Fintype.card C ≤ Y ^ 12 ∧ ∀ v, Valid b B v → ∀ d ∈ v, ∃ c, pt c = d := by
    refine ⟨(Fin Y ⊕ (Bool → Fin Y × Bool × Fin Y × Fin Y × Fin Y)) × Bool, inferInstance, ⟨.inl ⟨0, by omega⟩, true⟩,
      fun c => (c.1.map Fin.val (mk ∘ ·), c.2), ?_, ?_⟩
    · calc _ = (Y ^ 1 + (2 * Y ^ 4) ^ 2) * 2 := by simp; ring
        _ ≤ (Y ^ 10 + (Y * Y ^ 4) ^ 2) * Y := by gcongr; omega
        _ = 2 * Y ^ 11 := by ring
        _ ≤ Y * Y ^ 11 := by gcongr
        _ = _ := by ring
    · rintro v ⟨-, -, ν, e, P⟩ ⟨l | a, s⟩ hd
      · exact ⟨(.inl ⟨l, (P.legs l s hd).2.1.trans_le hb⟩, s), rfl⟩
      have (t : Bool) : (a t).Small b B := by
        have := P.small _ hd
        simp only [mate_mk, edged_inr, e, markOf, Sum.elim_inr, id, true_implies] at this
        cases s <;> cases t <;> first | exact this.1 | exact this.2
      choose c hc using fun t => hmk _ (this t)
      exact ⟨(.inr c, s), by simp [Function.comp_def, hc]⟩
  refine ⟨(Finset.univ.image fun c : Fin 4 × (Fin 3 → C) => (List.ofFn (pt ∘ c.2)).take c.1).filter (Valid b B), ?_,
    fun v => Finset.mem_filter.trans (and_iff_right_of_imp fun h => ?_)⟩
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    calc _ = 2 ^ 2 * Fintype.card C ^ 3 := by simp
      _ ≤ Y ^ 2 * (Y ^ 12) ^ 3 := by gcongr
      _ = _ := by ring
  · choose! c hc using hpt v h
    have hl := h.2.1
    refine Finset.mem_image.2 ⟨(⟨v.length, by omega⟩, fun i => c (v.getD i (leg 0))), Finset.mem_univ _,
      List.ext_getElem (by simpa using hl) fun i h1 h2 => ?_⟩
    rw [List.getElem_take, List.getElem_ofFn]
    simp [h2, hc]

end PlanarityCertificateLabels

open PlanarityCertificateLabels in
theorem labelledPlaneGraphStatement_holds : LabelledPlaneGraphStatement := by
  refine ⟨76, fun b M hb => ?_⟩
  have hY := Nat.le_self_pow two_ne_zero (M + b + 1)
  obtain ⟨N, hc, hN⟩ := exists_valid (b := b) (B := 4 * M) (Y := (M + b + 1) ^ 2) (by omega) (by nlinarith) (by omega)
  have loc {G : Net (ℕ ⊕ Label)} (h : ∀ v ∈ G, v ∈ N) (v) (hv : v ∈ G) := ((hN v).1 (h v hv)).2.2
  refine ⟨Label, N, by rwa [← pow_mul] at hc, fun v hv => ?_, fun G h hp => ?_, fun ls G h hp => tight (loc h) hp,
    fun E G D hM h3 => ?_⟩
  · exact ⟨((hN v).1 hv).2.1, fun l h => by simpa using ((hN v).1 hv).2.2.legs h⟩
  · exact (sound hb (loc h) hp).imp_left fun h => by omega
  have S := Simple.of_paired hb D.paired D.nodup D.legs
  obtain ⟨μ, P⟩ := exists_certificate (B := 4 * M) hb D (by
    have := Multiset.card_pos_iff_exists_mem.2 ⟨_, S.root_mem⟩
    have : (allPorts G).card ≤ G.card * 3 := by
      simpa [allPorts, Function.comp_def] using Multiset.sum_map_le_sum_map List.length (fun _ => 3) h3
    omega)
  let f (e : E) : Label := fun s => μ (.inr e, s)
  have hf (d) : markOf (fun l s => μ (.inl l, s)) (relabel f d) = μ d := by obtain ⟨l | e, s⟩ := d <;> rfl
  refine ⟨f, fun v hv => ?_, fun f' h' v hv => ?_⟩
  · have inj (d) (hd : d ∈ v) (c) (hc : c ∈ v) (e : relabel f d = relabel f c) : d = c :=
      (S.tour P).time_inj (mem_ports hv hd) (mem_ports hv hc) (by rw [← hf, e, hf])
    refine (hN _).2 ⟨(S.vertex_nodup hv).map_on inj, by simpa [rename] using h3 v hv, _, ?_,
      (passes_relabel f inj fun d _ => hf d).2 (P v hv)⟩
    rintro ⟨l | e, s⟩ <;> simp [markOf]
  · obtain ⟨ν, e, P'⟩ := glue (b := b) (B := 4 * M) (μ := fun d => markOf (fun _ _ => ⟨0, false, 0, 0, 0⟩) (relabel f' d))
      (fun v hv => by
        obtain ⟨n, -, ν, e, P⟩ := (hN _).1 (h' v hv)
        exact ⟨fun d => ν (relabel f' d), fun d h => e _ (edged_relabel.2 h),
          (passes_relabel f' (fun d hd c hc => List.inj_on_of_nodup_map n hd hc) fun _ _ => rfl).1 P⟩) D.paired
    refine List.map_congr_left ?_
    rintro ⟨l | a, s⟩ hd
    · rfl
    have (t : Bool) : f' a t = f a t := by
      refine (e (.inr a, t) (edged_inr _ _)).symm.trans (S.unique P P' _ ?_)
      have h1 := mem_ports hv hd
      have h2 := S.mate_mem h1 (edged_inr _ _)
      cases s <;> cases t <;> assumption
    simp [funext this]

end GaussianFoundations.Seed
