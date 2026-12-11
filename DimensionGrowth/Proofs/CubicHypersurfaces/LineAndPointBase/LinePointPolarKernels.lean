/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointZeroCentreStrata
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointSegreFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageCoefficientPencil
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks

/-! The opposite-scalar differential and coefficient conditions of the count with a base line and
isolated points. Equal-output pairs control all differential rank strata. On any three-space, the
nonzero fibres force two independent restrictions of the quadrics. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f : ℕ}

theorem jacobianDimension (M : NormalForms k 4 f) (shape : lineAndPoints M.base)
    (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1) (g : ℕ) :
    dimAtMost {p : Vec k 4 | (jacobian M.outputs p).rank≤g} g := by
  obtain ⟨U,two,_,fin,_⟩ := shape
  exact M.jacobianRank_dimension_of_equalPairs (M.quaternary_equalPairs_dimension gen
    (zeroLevel M U two fin) (fun y ny ↦ dimAtMost_of_affineDim_le _ (small y ny))) g

theorem nonzeroJacobian (M : NormalForms k 4 f) (shape : lineAndPoints M.base)
    (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1) (p : Vec k 4) (np : p≠0) :
    jacobian M.outputs p≠0 := by
  intro zero
  have sub : ((k ∙ p : Submodule k _) : Set _)⊆{x | (jacobian M.outputs x).rank≤0} := by
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    have scaled : jacobian M.outputs (c • p)=0 := by
      ext i j
      have row : (jacobian M.outputs (c • p)).row i=c • (jacobian M.outputs p).row i := by
        rw [M.jacobian_quadric_row,M.jacobian_quadric_row,mulVec_smul]
      simpa [zero] using congrFun row j
    simp [scaled]
  have cap := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (jacobianDimension M shape gen small 0))
  rw [subspace_affineDim,finrank_span_singleton np] at cap
  norm_num at cap

omit [NeZero (2:k)] in
theorem restrictionRank (M : NormalForms k 4 f) (shape : lineAndPoints M.base)
    (small : ∀ y≠0,affineDim (M.fiber y)≤1) (W : Submodule k (Vec k 4)) (three : 3≤finrank k W) :
    2≤finrank k (outputDirections M.mapValue W) := by
  let V := outputDirections M.mapValue W
  obtain ⟨U,two,_,fin,_⟩ := shape
  have zero := zeroLevel M U two fin
  let C : Chart k 4 := ⟨List.ofFn M.outputs,[]⟩
  have treats : C.carrier=M.fiber 0 := by ext x;simp [C,Chart.carrier,NormalForms.fiber,NormalForms.mapValue,funext_iff]
  obtain ⟨b,cz⟩ := C.exists_bound
  have cx := treats ▸ Chart.complexity_carrier cz
  obtain ⟨_,comp⟩ := constructibleComplement_bound 4 _
  let S := (W:Set _) ∩ (M.fiber 0)ᶜ
  have fibres (y : Vec k f) : dimAtMost {x | x∈S ∧ ∀ i,eval x (M.outputs i)=y i} 1 := by
    by_cases nz : y=0
    · subst y
      exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx.1.2 (show M.mapValue x=0 from funext hx.2))
    exact dimAtMost_subset (fun x hx ↦ show M.mapValue x=y from funext hx.2) (dimAtMost_of_affineDim_le _ (small y nz))
  have le := constructible_fibre_dimension S ⟨_,(quadricZeroCentre_linearSpace_complexity W).inter (comp k _ cx)⟩ M.outputs fibres
  have image : M.mapValue '' S ⊆ V := by
    rintro _ ⟨x,h,rfl⟩
    exact Submodule.subset_span ⟨x,h.1,0,W.zero_mem,by rw [M.quadraticValue_origin,sub_zero]⟩
  by_contra! few
  change finrank k V<2 at few
  have bound : affineDim S≤2 := (le.trans (add_le_add_left (affineDim_mono image) (1:WithBot ℕ∞))).trans (by
    rw [subspace_affineDim]
    have h : (finrank k V : WithBot ℕ∞)≤1 := by exact_mod_cast (show finrank k V≤1 by omega)
    exact (add_le_add_left h 1).trans (by decide))
  have all := dimAtMost_union zero (dimAtMost_of_affineDim_le S (d:=2) bound)
  have sub : (W:Set _)⊆M.fiber 0 ∪ S := fun x hx ↦ by by_cases z : x∈M.fiber 0;exact Or.inl z;exact Or.inr ⟨hx,z⟩
  have cap := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost all)
  rw [subspace_affineDim] at cap
  have : finrank k W≤2 := by exact_mod_cast cap
  omega

omit [NeZero (2:k)] in
theorem coefficientDimension (M : NormalForms k 4 f) (shape : lineAndPoints M.base)
    (small : ∀ y≠0,affineDim (M.fiber y)≤1) (p : Vec k 4) (low : (jacobian M.outputs p).rank≤1)
    (P : Vec k 4 → k) :
    dimAtMost (constantPhaseFrequencies P M.mapValue (jacobian M.outputs p).mulVecLin.ker) ((f-2:ℕ):ℤ) := by
  let J := (jacobian M.outputs p).mulVecLin
  have sum := J.finrank_range_add_finrank_ker
  rw [show finrank k J.range=(jacobian M.outputs p).rank from finrank_range_mulVecLin _,finrank_fin_fun] at sum
  have rankBound : 3≤finrank k J.ker := by omega
  have cost := restrictionRank M shape small J.ker rankBound
  rcases constantPhaseFrequencies_codim P M.mapValue J.ker with empty | ⟨_,bound⟩
  · exact Or.inl empty
  apply dimAtMost_of_affineDim_le
  exact bound.trans (by exact_mod_cast Nat.sub_le_sub_left cost f)

theorem pencilRankCodimension (M : NormalForms k 4 f) (four : 4≤f) (shape : lineAndPoints M.base)
    (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1) (D : Mat k 4) (r : ℕ) :
    codimAtLeast {c : Vec k f | (quadricHessian k 4 (∑ i,c i • M.outputs i)+D).rank≤r} (4-r) := by
  simpa only [Nat.sub_zero] using M.quadraticPencil_rankCodim D 0 r (by omega)
    (fun g ↦ by simpa only [Nat.add_zero] using jacobianDimension M shape gen small g)

end DimensionGrowth.LinePoint
