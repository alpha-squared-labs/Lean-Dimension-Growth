/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonOpenBinaryPairing
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ZModLocallyConstant

/-! Weak Lefschetz from the mod-two Yoneda pairing on the open complement. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option quotPrecheck false
local notation "line" X:arg => constantModuleSheaf (ZMod 2) (Scheme.smallEtaleTopology X)
local notation "J" j:arg => etaleModuleExtensionByZero.{0,0} (ZMod 2) j

/-- A perfect mod-two Yoneda pairing for the open complement implies
injectivity at the middle degree and bijectivity below for every cyclic
binary coefficient sheaf on the original projective closed immersion. -/
theorem projectiveFibre_restriction_of_extDuality {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {N r : ℕ} (fs : Fin (r+1) → Poly K (N+1)) (ds : Fin (r+1) → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i+1)) (room : r < N)
    (trace : let U := projectiveComplement fs
      let M := (J U.ι).obj (line U.toScheme)
      ∃ tr : Ext (line _) M (2*N) →+ ZMod 2, Ext.IsDualityPerfect (line _) M (2*N) tr M)
    (a q : ℕ) (low : q ≤ N-(r+1)) :
    let f := etaleCohomologyRestrictionMap.{0,0,1} (fibreInclusion fs (fun i ↦ ds i+1) hom)
      (projectiveConstantCoefficient _ (2^(a+1))) q
    Function.Injective f ∧ (q < N-(r+1) → Function.Bijective f) := by
  let U := projectiveComplement fs
  let M := (J U.ι).obj (line U.toScheme)
  obtain ⟨tr, dual⟩ := trace
  apply projectiveFibre_restriction_of_binaryDuality fs ds hom room
    (projectiveConstantCoefficient U.toScheme 2) (nsmul_id_constantSheaf_zmod 2 _)
    (B := ZMod 2) _ _ a q low
  · intro t ht
    have degrees : t + (2*N-t) = 2*N := by omega
    let cup := Ext.dualityPairing (line _) M (2*N) tr M degrees
    exact (cup.compl₂ (complementOrdinaryBinaryExt U.ι _).symm.toAddMonoidHom).comp
      (complementCompactBinaryExt U.ι _).symm.toAddMonoidHom
  · intro t ht x y h
    apply (complementCompactBinaryExt U.ι t).symm.injective
    apply (dual t (2*N-t) (by omega)).injective
    ext v
    have eq := DFunLike.congr_fun h ((complementOrdinaryBinaryExt U.ι _) v)
    change tr (((complementCompactBinaryExt U.ι t).symm x).comp
      ((complementOrdinaryBinaryExt U.ι (2*N-t)).symm ((complementOrdinaryBinaryExt U.ι (2*N-t)) v)) (by omega)) =
      tr (((complementCompactBinaryExt U.ι t).symm y).comp
      ((complementOrdinaryBinaryExt U.ι (2*N-t)).symm ((complementOrdinaryBinaryExt U.ι (2*N-t)) v)) (by omega)) at eq
    rwa [AddEquiv.symm_apply_apply] at eq

end DimensionGrowth.Marmon
