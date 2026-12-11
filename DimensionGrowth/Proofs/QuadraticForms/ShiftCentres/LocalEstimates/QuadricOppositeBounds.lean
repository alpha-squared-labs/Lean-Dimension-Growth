/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftActive
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRegularLocus
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftCriticalLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagDescent

/-! Assembly of the displacement and deletion inequalities in the quadric-span count in effective
rank at least ten. Only the rank-at-most-two stratum needs a codimension-five input. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n R : ℕ}

private theorem codim_subset {U V : Set (Vec k n)} {j i : ℕ} (incl : U ⊆ V)
    (bound : codimAtLeast V j) (le : i ≤ j) : codimAtLeast U i := by
  rcases bound with empty | ⟨size,dim⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ incl))
  · exact Or.inr ⟨le.trans size,(affineDim_mono incl).trans (dim.trans (by exact_mod_cast Nat.sub_le_sub_left le n))⟩

/-- The displayed opposite-scalar rank table follows from the
codimension-five bound on displacements of Hessian rank at most two. -/
theorem normalFlag_oppositeRanks [IsAlgClosed k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (rank : 3 ≤ R)
    (span : finrank k S+3=n) (essential : 8 ≤ effective F)
    (two : codimAtLeast {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2} 5) :
    ∀ m, codimAtLeast {h | h ∉ sectionVertex F H ∧ (hessian F h).rank=m}
      (if Even m then 9-2*m else 7-2*m) := by
  intro m
  by_cases zero : m=0
  · subst m
    left
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro h ⟨outside,hr⟩
    apply outside
    have inside : h ∈ H := by
      by_contra off
      have := normalFlag_offHessian_rank hom flag h off
      omega
    let M := hessian F h
    have dim : finrank k M.mulVecLin.range = 0 := (Matrix.finrank_range_mulVecLin _).trans hr
    have z := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp dim)
    refine ⟨inside,fun x _ ↦ ?_⟩
    have val := (quadricHessian_spec (cubicPolar_homogeneous hom h)).2.2 x
    have van : M *ᵥ x = 0 := DFunLike.congr_fun z x
    change x ⬝ᵥ (cubicHessianMap F h) *ᵥ x = 2 * eval x (polar F h) at val
    rw [show cubicHessianMap F h = M from cubicHessianMap_apply hom h,van,dotProduct_zero] at val
    exact (mul_eq_zero.mp val.symm).resolve_left (NeZero.ne (2:k))
  by_cases small : m≤2
  · refine codim_subset (V := {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2}) ?_ two ?_
    · rintro h ⟨out,eq⟩
      exact ⟨out,eq.trans_le small⟩
    · interval_cases m <;> first | contradiction | decide
  by_cases mid : m≤4
  · refine codim_subset (V := {h | (hessian F h).rank ≤ 4}) ?_
      (normalFlag_lowHessian_codim hom flag rank span essential) ?_
    · rintro h ⟨_,eq⟩
      exact eq.trans_le mid
    · have lo : 3 ≤ m := by omega
      interval_cases m <;> decide
  have z : (if Even m then 9-2*m else 7-2*m)=0 := by split <;> omega
  rw [z]
  exact Or.inr ⟨Nat.zero_le _,by simpa using (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ n)⟩

/-- Both rank and deletion tests hold for every transverse flag of
rank at least four on a cubic with at least nine effective variables.
The endpoint inequality applies to any geometric hyperplane. -/
theorem normalFlag_opposite_highRanks [IsAlgClosed k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (rank : 4 ≤ R)
    (span : finrank k S+3=n) (essential : 9 ≤ effective F) :
    (∀ m, codimAtLeast {h | h ∉ sectionVertex F H ∧ (hessian F h).rank=m}
      (if Even m then 9-2*m else 7-2*m)) ∧
    ∀ J : Submodule k (Vec k n), finrank k J+1=n →
      codimAtLeast {h | h ∉ sectionVertex F H ∧ ∀ x ∈ J, eval (x+h) F = eval x F} 5 := by
  have lower : 3 ≤ R := by omega
  obtain ⟨_,_,_,_,_,_,_,transverse⟩ := flag.2.2.2
  have two : codimAtLeast {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2} 5 := by
    by_cases high : 5 ≤ R
    · exact codim_subset (Set.Subset.rfl) (lowHessian_transverseCodim hom flag lower span) high
    · have active : n+2 ≤ effective F+finrank k A := by omega
      exact codim_subset (Set.Subset.rfl) (lowHessian_activeTransverseCodim hom flag lower span active) (by omega)
  have all := normalFlag_oppositeRanks hom flag lower span (by omega) two
  exact ⟨all,cubicHyperplaneTranslation_codim hom _ (by omega) all⟩

/-- The residue-field contract follows from the codimension-five
stratum at transverse rank three, even with a dimension-dependent
prime cutoff for that stratum. -/
theorem oppositeShifts_of_transverseThree
    (three : ∀ n : ℕ, ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
      p₀ < ringChar k → 9 ≤ n → geoForm 3 F → effective F=n → singularCodim F 3 → quadricSpan F →
      ∀ (A S H : Submodule (Alg k) (Vec (Alg k) n)), finrank (Alg k) S+3=n →
        normalFlag (geometric F) A S H 3 →
        codimAtLeast {h | h ∉ sectionVertex (geometric F) H ∧ (hessian (geometric F) h).rank ≤ 2} 5) :
    Claim.oppositeShiftGeometry := by
  intro n
  obtain ⟨p₀,test⟩ := three n
  refine ⟨1,max p₀ 3,?_⟩
  intro k _ _ F prime nine cubic essential codim comp
  have large : 3 < ringChar (Alg k) := (le_max_right _ _).trans_lt prime |>.trans_eq (Algebra.ringChar_eq k (Alg k))
  have nonzero (m : ℕ) (pos : 0<m) (small : m≤3) : (m:Alg k)≠0 :=
    fun zero ↦ (small.trans_lt large).not_ge (Nat.le_of_dvd pos ((ringChar.spec (Alg k) m).mp zero))
  let : NeZero (2:Alg k) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  obtain ⟨D,height,components,⟨S,A,R,width,rank,flag⟩,_⟩ :=
    quadricSpan_groundHyperplane cubic.1 (by omega) codim comp
  let H := baseSpace D
  have hdim : finrank (Alg k) H+1=n := by simpa only [H,baseSpace_finrank] using height
  have baseSize : 9 ≤ effective F := by rw [essential]; exact nine
  have geometricSize : 9 ≤ effective (geometric F) := (effective_baseChange (E:=Alg k) F).symm ▸ baseSize
  have ranks : ∀ m, codimAtLeast {h | h ∉ sectionVertex (geometric F) H ∧ (hessian (geometric F) h).rank=m}
      (if Even m then 9-2*m else 7-2*m) := by
    rcases Nat.eq_or_lt_of_le rank with rfl | high
    · have two := test k F ((le_max_left _ _).trans_lt prime) nine cubic essential codim comp A S H width flag
      exact normalFlag_oppositeRanks (F:=geometric F) (cubic.1.map _) flag le_rfl width
        (Nat.le_trans (by decide : 8≤9) geometricSize) two
    · exact (normalFlag_opposite_highRanks (cubic.1.map _) flag high width geometricSize).1
  refine ⟨H,[H],by simp,?_,by simp,components,ranks,?_⟩
  · simpa using hdim
  · intro J mem
    have eq : J=H := by simpa using mem
    exact cubicHyperplaneTranslation_codim (cubic.1.map _) _ (by omega) ranks J (eq ▸ hdim)

/-- At transverse rank three the regular and critical parts each
have codimension at least five in the original displacement space. -/
theorem lowHessian_transverseThree [IsAlgClosed k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H 3) (span : finrank k S+3=n)
    (full : effective F=n) (large : 9≤n) :
    codimAtLeast {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2} 5 := by
  obtain ⟨_,_,_,_,_,_,_,rA⟩ := flag.2.2.2
  have reg := lowHessian_regular_dimension hom flag le_rfl span (by omega)
  have size : finrank k A+1=n-5 := by omega
  rw [size] at reg
  let C := {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2 ∧ ∀ a ∈ A, hessian F h *ᵥ a=0}
  have crit : dimAtMost C (n-5 : ℕ) := by
    rcases lowHessian_criticalTransverseCodim hom flag span full large with empty | ⟨_,dim⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ dim
  refine Or.inr ⟨by omega,?_⟩
  apply affineDim_le_of_dimAtMost
  apply dimAtMost_subset _ (dimAtMost_union reg crit)
  rintro h ⟨out,low⟩
  by_cases all : ∀ a ∈ A, hessian F h *ᵥ a=0
  · exact Or.inr ⟨out,low,all⟩
  · push Not at all
    exact Or.inl ⟨out,low,all⟩

/-- Both geometric assertions of the `Claim.oppositeShifts` residue-field contract,
including transverse rank three, hold in every characteristic above three. -/
theorem oppositeShifts_bound : Claim.oppositeShiftGeometry := by
  apply oppositeShifts_of_transverseThree
  intro n
  refine ⟨3,?_⟩
  intro k _ _ F prime large cubic full _ _ A S H span flag
  have char := prime.trans_eq (Algebra.ringChar_eq k (Alg k))
  let : NeZero (2:Alg k) := ⟨fun z ↦ (by omega : 2 < ringChar (Alg k)).not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec (Alg k) 2).mp (by simpa using z)))⟩
  have eff : effective (geometric F)=n := (effective_baseChange (E:=Alg k) F).trans full
  exact lowHessian_transverseThree (cubic.1.map _) flag span eff large

end DimensionGrowth
