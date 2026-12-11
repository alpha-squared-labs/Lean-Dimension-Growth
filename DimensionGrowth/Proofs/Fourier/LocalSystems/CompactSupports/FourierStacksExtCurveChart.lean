/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveSeparatingChart
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtComparison

/-! A cofinite finite étale parameter chart on an arbitrary smooth irreducible
geometric curve. The affine separating parameter is the Stacks construction
already available in the project. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The dimension at each closed point of a smooth geometric curve is one,
by its discrete valuation ring. These closed points compute the global
topological Krull dimension. -/
theorem fourierSmoothCurve_dimension {K : Type} [Field K] [IsAlgClosed K]
    {Z : Scheme.{0}} [IsIntegral Z] (p : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 p] :
    topologicalKrullDim Z = 1 := by
  have := SmoothOfRelativeDimension.smooth 1 p
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace p
  have dim (x : Z) (closed : IsClosed {x}) : ringKrullDim (Z.presheaf.stalk x) = 1 := by
    have := smoothCartier_closedPointDVR p x closed
    exact IsDiscreteValuationRing.ringKrullDim_eq_one _
  let := specializationOrder Z
  refine le_antisymm ?_ ?_
  · rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    refine iSup_le fun x ↦ ?_
    obtain ⟨y,hy,closed⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
    have hxy : y ≤ x := specializes_iff_mem_closure.mpr hy
    calc
      (Order.coheight x : WithBot ℕ∞) ≤ Order.coheight y := by exact_mod_cast Order.coheight_anti hxy
      _ = 1 := (ringKrullDim_stalk_eq_coheight y).symm.trans (dim y closed)
  · obtain ⟨x,_,closed⟩ := nonempty_inter_closedPoints
      (Set.univ_nonempty : (Set.univ : Set Z).Nonempty) isOpen_univ.isLocallyClosed
    rw [← dim x closed,ringKrullDim_stalk_eq_coheight]
    exact TauCeti.coheight_le_topologicalKrullDim x

/-- Every nonempty open in an irreducible Noetherian curve misses finitely
many points. A generic point of any closed irreducible component of the
complement is already a closed point of the curve. -/
theorem fourierCurve_cofiniteOpen {Z W : Scheme.{0}} [IrreducibleSpace Z] [NoetherianSpace Z]
    [Nonempty W] (i : W ⟶ Z) [IsOpenImmersion i] (dim : topologicalKrullDim Z ≤ 1) :
    Finite {x : Z // x ∉ Set.range i} := by
  let S := Set.range i
  have op : IsOpen S := i.isOpenEmbedding.isOpen_range
  have generic : genericPoint Z ∈ S := (genericPoint_specializes (i (Classical.arbitrary W))).mem_open op ⟨_,rfl⟩
  obtain ⟨T,fin,closed,irr,cover⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible op.isClosed_compl
  change Finite ↥Sᶜ
  apply Set.Finite.to_subtype
  rw [cover]
  refine fin.sUnion fun C mem ↦ ?_
  have h := (irr C mem).isGenericPoint_genericPoint (closed C mem)
  have off : (irr C mem).genericPoint ∉ S := by
    change _ ∈ Sᶜ
    rw [cover]
    exact Set.mem_sUnion.mpr ⟨C,mem,h.mem⟩
  have pt := curve_closedPoint_of_ne_generic (x := (irr C mem).genericPoint) dim (fun eq ↦ off (eq.symm ▸ generic))
  rw [← h.def,pt.closure_eq]
  exact Set.finite_singleton _

/-- A single cofinite open of the curve is finite étale over a principal
open of the affine line, including the compatibility over the ground field. -/
theorem fourierSmoothCurve_parameterChart {K : Type} [Field K] [IsAlgClosed K]
    {Z : Scheme.{0}} [IsIntegral Z] [NoetherianSpace Z] (p : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 p] :
    ∃ (W : Scheme.{0}) (_ : IsIntegral W) (_ : CompactSpace W) (i : W ⟶ Z) (_ : IsOpenImmersion i),
      Finite {x : Z // x ∉ Set.range i} ∧ ∃ (D : K[X]) (_ : D ≠ 0) (π : W ⟶ parameterOpen D),
        IsFinite π ∧ Etale π ∧ π ≫ parameterStructure D = i ≫ p := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨R,u,hu,pt,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show genericPoint Z ∈ (⊤ : Z.Opens) from trivial)
  have : Nonempty (Spec R) := ⟨pt.choose⟩
  have : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion u
  have : IsDomain R := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  let q := u ≫ p
  let : Algebra K R := (Spec.preimage q).hom.toAlgebra
  have fac : Spec.algebraMap K R = q := Spec.map_preimage q
  have ft : LocallyOfFiniteType (Spec.map (Spec.preimage q)) := by
    rw [Spec.map_preimage]
    exact inferInstanceAs (LocallyOfFiniteType (u ≫ p))
  have : Algebra.FiniteType K R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft)
  have : SmoothOfRelativeDimension 1 q := inferInstanceAs (SmoothOfRelativeDimension (0+1) (u ≫ p))
  have dR : ringKrullDim R = 1 := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).symm.trans
    (fourierSmoothCurve_dimension q)
  obtain ⟨a,nza,D,nz,π,finite,et,base,_⟩ := CurveInterpolation.exists_finite_etale_specAway K R dR
  have : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nza)
  let W := Spec (.of (Localization.Away a))
  let v := Spec.algebraMap R (Localization.Away a)
  refine ⟨W,inferInstanceAs (IsIntegral (Spec (.of (Localization.Away a)))),inferInstanceAs (CompactSpace (Spec _)),
    v ≫ u,inferInstanceAs (IsOpenImmersion (Spec.algebraMap R (Localization.Away a) ≫ u)),
    fourierCurve_cofiniteOpen (v ≫ u) (fourierSmoothCurve_dimension p).le,D,nz,π,finite,et,?_⟩
  have line : parameterStructure D = Spec.algebraMap K (Localization.Away D) := by
    rw [parameterStructure,parameterInclusion,← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact (IsScalarTower.algebraMap_apply K (Polynomial K) (Localization.Away D) x).symm
  rw [line,base,Category.assoc]
  change Spec.algebraMap K (Localization.Away a) = v ≫ q
  rw [← fac]
  change _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact IsScalarTower.algebraMap_apply K R (Localization.Away a) x

end DimensionGrowth
