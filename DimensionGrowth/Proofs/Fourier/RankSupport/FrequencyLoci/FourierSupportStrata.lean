/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Sources
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata

/-! The bounded joint support and ordinary-degree support conclusions of `Claim.fourierSupport`
follow from the perverse Fourier estimates and a stratification by fibre dimension. -/

public noncomputable section
open scoped Classical
open MvPolynomial
namespace DimensionGrowth

private theorem fourier_fibreDimension_complexity (b : ℕ) :
    ∃ D, ∀ (k : Type) [Field k] [Fintype k] (r n : ℕ) (A : Phase k r n), A.bounded b →
      ∀ e : ℕ, complexity {z | affineDim (A.domain z)=e} D := by
  choose d count using fibreDimensionStratum_complexity
  let R := Finset.range (b+1)
  let D := R.sup (fun r ↦ R.sup (fun n ↦ R.sup (fun e ↦ d r n b e)))
  refine ⟨max b D,?_⟩
  intro k _ _ r n A hb e
  have rn : r+n ≤ b := hb.1.1
  have split (z : Vec (Alg k) r) : {x | Fin.append z x ∈ joint A.domain} = A.domain z := by
    ext x
    change (fun j ↦ Fin.append z x (j.natAdd r)) ∈ A.domain (fun j ↦ Fin.append z x (j.castAdd n)) ↔ _
    simp only [Fin.append_left,Fin.append_right]
  by_cases le : e ≤ n
  · have nonempty (z : Vec (Alg k) r) (eq : affineDim (A.domain z)=e) : (A.domain z).Nonempty := by
      by_contra! empty
      rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at eq
      exact WithBot.bot_ne_coe eq
    have h := count r n b e (Alg k) (joint A.domain) hb.1
    simp only [split,show ∀ z, (A.domain z).Nonempty ∧ affineDim (A.domain z)=e ↔ affineDim (A.domain z)=e
      from fun z ↦ ⟨And.right,fun eq ↦ ⟨nonempty z eq,eq⟩⟩] at h
    apply h.enlarge
    apply le_trans _ (le_max_right b D)
    have er : e ∈ R := Finset.mem_range.mpr (by omega)
    have nr : n ∈ R := Finset.mem_range.mpr (by omega)
    have rr : r ∈ R := Finset.mem_range.mpr (by omega)
    exact ((Finset.le_sup (f := fun u ↦ d r n b u) er).trans
      (Finset.le_sup (f := fun v ↦ R.sup (fun u ↦ d r v b u)) nr)).trans
        (Finset.le_sup (f := fun y ↦ R.sup (fun v ↦ R.sup (fun u ↦ d y v b u))) rr)
  · have empty : {z | affineDim (A.domain z)=e} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z eq
      have h := (affineDim_mono (Set.subset_univ (A.domain z))).trans_eq (affineDim_univ n)
      rw [show affineDim (A.domain z)=e from eq] at h
      exact le (by exact_mod_cast h)
    rw [empty]
    exact ⟨(Nat.le_add_right r n).trans (rn.trans (le_max_left ..)),[],by simp,by simp,by simp⟩

/-- A nonzero stalk locus is a union of whole positive-rank lisse
pieces. Uniformity survives fixing i and arbitrary geometric parameters. -/
theorem fourier_rankSupport_complexity (H : EtaleData) (fourier : Claim.perverseFourierInput H) (b : ℕ) :
    ∃ D, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ i, complexity {z | H.rank A ψ z i ≠ 0} D := by
  obtain ⟨c,strata⟩ := fourier.1 b
  refine ⟨b+c*c,?_⟩
  intro k _ _ p n A ψ odd hb hψ i
  obtain ⟨parts,count,cover,lisse⟩ := strata k p n A ψ odd hb hψ i
  let keep := parts.filter (fun T ↦ ∃ x ∈ T, H.rank A ψ x i ≠ 0)
  have sized : keep.length ≤ c := (List.length_filter_le ..).trans count
  have src (t : Fin keep.length) : keep.get t ∈ parts := (List.mem_filter.mp (keep.get_mem t)).1
  have on (t : Fin keep.length) (z) (hz : z ∈ keep.get t) : H.rank A ψ z i ≠ 0 := by
    obtain ⟨x,hx,nz⟩ : ∃ x ∈ keep.get t, H.rank A ψ x i ≠ 0 := by simpa using (List.mem_filter.mp (keep.get_mem t)).2
    rwa [(lisse _ (src t)).2.2 z hz x hx]
  have eq : {z | H.rank A ψ z i ≠ 0} = ⋃ t : Fin keep.length, keep.get t := by
    ext z
    constructor
    · intro nz
      obtain ⟨T,inParts,mem⟩ := cover z
      have inKeep : T ∈ keep := List.mem_filter.mpr ⟨inParts,by simpa using (show ∃ x ∈ T, H.rank A ψ x i ≠ 0 from ⟨z,mem,nz⟩)⟩
      obtain ⟨t,rfl⟩ := List.mem_iff_get.mp inKeep
      exact Set.mem_iUnion.mpr ⟨t,mem⟩
    · intro hz
      obtain ⟨t,mem⟩ := Set.mem_iUnion.mp hz
      exact on t z mem
  rw [eq]
  exact (complexity_iUnion_fin _ (fun t ↦ (lisse _ (src t)).1)).enlarge <|
    Nat.add_le_add ((Nat.le_add_right p n).trans hb.1.1) (Nat.mul_le_mul_right _ sized)

/-- Both exact joint complexity and the ordinary fibrewise codimension
in `Claim.fourierSupport`, also for a bounded invertible Kummer twist. -/
theorem fourier_ordinarySupport (H : EtaleData) (fourier : Claim.perverseFourierInput H) :
    ∀ b : ℕ, ∃ D, ∀ (k : Type) [Field k] [Fintype k] (p n m : ℕ) (T : Twists k p n m)
      (ψ : AddChar k ℂ), ringChar k ≠ 2 → ψ ≠ 1 → T.size b → T.finiteFibres → ∀ e i : ℕ,
      let supp := fun z ↦ {w | H.rank T.family ψ (Fin.append z w) i ≠ 0}
      complexity (joint (fun z ↦ {w | affineDim (T.domain z) = e ∧ w ∈ supp z})) D ∧
      ∀ z, affineDim (T.domain z)=e → codimAtLeast (supp z) (i-e) := by
  intro b
  obtain ⟨d,dims⟩ := fourier_fibreDimension_complexity b
  obtain ⟨r,ranks⟩ := fourier_rankSupport_complexity H fourier b
  refine ⟨d+r+d*r,?_⟩
  intro k _ _ p n m T ψ odd nontriv size finite e i supp
  refine ⟨?_,fun z eq ↦ fourier.2.1 k p n m T ψ odd ⟨b,size⟩ finite nontriv z e i eq⟩
  have dim := dims k (p+m) n T.family size.2.2.2.1 e
  have rank := ranks k (p+m) n T.family ψ odd size.2.2.2.1 nontriv i
  convert dim.inter rank using 1
  ext x
  have split : Fin.append (front x) (back x) = x := by
    funext l; cases l using Fin.addCases <;> simp only [front,back,Fin.append_left,Fin.append_right]
  change (affineDim (T.domain (front x))=e ∧ H.rank T.family ψ (Fin.append (front x) (back x)) i ≠ 0) ↔ _
  rw [split]
  rfl

end DimensionGrowth
