/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! On a three-space through the common base line, at least two independent
quadratic outputs survive when every nonzero affine fibre has dimension at
most one. This controls the coefficient displacements in the rank-one
base branch of the single-line count with small nonzero fibres. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {f : ℕ}

/-- If an entire coset of a vector plane has one output value, the affine
fibre at that value has dimension at least two. -/
theorem normalForms_planeCoset_fibreDimension {n : ℕ} (M : NormalForms k n f)
    (U : Submodule k (Vec k n)) (two : finrank k U=2) (x : Vec k n) (y : Vec k f)
    (constant : ∀ u∈U,M.mapValue (x+u)=y) : 2≤affineDim (M.fiber y) := by
  let P (i : Fin n) : Poly k (n+0) := X (i.castAdd 0)-C (x i)
  have sub : (U : Set _) ⊆ parametrizedImage (M.fiber y) P := by
    intro u hu
    exact ⟨x+u,constant u hu,Fin.elim0,funext fun i ↦ by simp [P]⟩
  have le := (affineDim_mono sub).trans (parametrizedImage_dimension _ P)
  simpa [subspace_affineDim,two] using le

/-- A direction outside the base plane forces a second independent output
on any larger linear space containing the plane. Otherwise interpolation
on each affine line through that direction would put a whole plane in its
nonzero output fibre. -/
theorem singleLine_restriction_outputRank (M : NormalForms k 4 f)
    (U W : Submodule k (Vec k 4)) (two : finrank k U=2)
    (base : M.fiber 0=(U : Set _)) (larger : U<W)
    (small : ∀ y≠0,affineDim (M.fiber y)≤1) :
    2≤finrank k (outputDirections M.mapValue W) := by
  let V := outputDirections M.mapValue W
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_lt larger
  have zero (u) : M.mapValue u=0 ↔ u∈U := Set.ext_iff.mp base u
  have nz : M.mapValue x≠0 := fun h ↦ out ((zero x).mp h)
  have mem (w : Vec k 4) (hw : w∈W) : M.mapValue w∈V :=
    Submodule.subset_span ⟨w,hw,0,W.zero_mem,by rw [M.quadraticValue_origin,sub_zero]⟩
  by_contra! low
  have all : k ∙ M.mapValue x=V := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (mem x hx)) (by
      rw [finrank_span_singleton nz]
      change finrank k V<2 at low
      omega)
  have flat (u : Vec k 4) (hu : u∈U) : M.mapValue (x+u)=M.mapValue x := by
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (all ▸ mem (x+u) (W.add_mem hx (larger.le hu)))
    suffices a=1 by simpa [this] using eq.symm
    by_contra different
    let b := (1-a)⁻¹
    have normal : 1-b+b*a=0 := by
      dsimp [b]
      field_simp [sub_ne_zero.mpr (Ne.symm different)]
      ring
    have root : M.mapValue (x+b • u)=0 := by
      funext i
      rw [show M.mapValue (x+b • u) i=eval (x+b • u) (M.outputs i) from rfl,
        quadratic_endpoint_interpolation (M.quadratic i)]
      change (1-b)*M.mapValue x i+b*M.mapValue (x+u) i-b*(1-b)*M.mapValue u i=0
      rw [←eq,(zero u).mpr hu]
      change (1-b)*M.mapValue x i+b*(a*M.mapValue x i)-b*(1-b)*0=0
      linear_combination M.mapValue x i * normal
    exact out (by simpa using U.sub_mem ((zero _).mp root) (U.smul_mem b hu))
  have dim := (normalForms_planeCoset_fibreDimension M U two x _ flat).trans (small _ nz)
  exact (by decide : ¬(2:WithBot ℕ∞)≤1) dim

/-- At a point of the base where the differential has rank at most one,
two independent quadratic outputs restrict to its actual kernel. -/
theorem singleLine_lowJacobian_outputRank [NeZero (2:k)] (M : NormalForms k 4 f)
    (line : singleLine M.base) (small : ∀ y≠0,affineDim (M.fiber y)≤1)
    (p : Vec k 4) (on : M.mapValue p=0) (low : (jacobian M.outputs p).rank≤1) :
    2≤finrank k (outputDirections M.mapValue (jacobian M.outputs p).mulVecLin.ker) := by
  obtain ⟨U,two,base⟩ := normalForms_singleLine_zeroFiber M line
  let J := (jacobian M.outputs p).mulVecLin
  have zero (u) : M.mapValue u=0 ↔ u∈U := Set.ext_iff.mp base u
  have hp := (zero p).mp on
  have incl : U≤J.ker := by
    intro u hu
    have chord := M.quadraticValue_chord p u
    rw [(zero _).mpr (U.add_mem hp hu),(zero _).mpr (U.sub_mem hp hu),sub_zero] at chord
    exact (smul_eq_zero.mp chord.symm).resolve_left (NeZero.ne _)
  have large : U<J.ker := lt_of_le_of_ne incl (by
    intro eq
    have dim := J.finrank_range_add_finrank_ker
    rw [←eq,two,finrank_fin_fun] at dim
    rw [←finrank_range_mulVecLin] at low
    change finrank k J.range≤1 at low
    omega)
  exact singleLine_restriction_outputRank M U J.ker two base large small

/-- For any residual phase, constancy on this kernel imposes at least
two conditions on the free coefficient displacement. -/
theorem singleLine_lowJacobian_coefficientDimension [NeZero (2:k)] (M : NormalForms k 4 f)
    (line : singleLine M.base) (small : ∀ y≠0,affineDim (M.fiber y)≤1)
    (p : Vec k 4) (on : M.mapValue p=0) (low : (jacobian M.outputs p).rank≤1)
    (P : Vec k 4 → k) :
    dimAtMost (constantPhaseFrequencies P M.mapValue (jacobian M.outputs p).mulVecLin.ker) ((f-2 : ℕ):ℤ) := by
  have two := singleLine_lowJacobian_outputRank M line small p on low
  rcases constantPhaseFrequencies_codim P M.mapValue (jacobian M.outputs p).mulVecLin.ker with empty | ⟨_,le⟩
  · exact Or.inl empty
  · apply dimAtMost_of_affineDim_le
    exact le.trans (by exact_mod_cast Nat.sub_le_sub_left two f)

end DimensionGrowth
