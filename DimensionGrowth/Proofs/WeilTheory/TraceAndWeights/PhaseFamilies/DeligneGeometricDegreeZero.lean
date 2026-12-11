/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricTraceFormula
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenCartesianBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactDegreeZero
public import TauCeti.AlgebraicGeometry.Compactification.BaseChange

/-! Geometric compact sections on a nonproper preirreducible fibre, before
and after the inverse limit and rationalization of the coefficient tower. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) [QuasiCompact j.immersion]


/-- At each locally constant coefficient level a compact geometric section vanishes
as soon as the geometric interior is preirreducible and nonproper. -/
theorem geometricCompactDegreeZero_level
    [geom : PreirreducibleSpace (pullback f (specAlgebraMap k Ω) : Scheme.{0})]
    (nonproper : ¬ IsProper (pullback.snd f (specAlgebraMap k Ω))) (R : Type) [CommRing R]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) {P : ObjectProperty (ModuleCat.{0} R)}
    (lisse : F.IsLocallyConstantIn _ P) :
    IsZero (((extensionByZero j.immersion R) ⋙ realizedLinearFunctor R (arithmeticPullback (fieldBaseChangeProj (Over.mk j.toBase) Ω) AddCommGrpCat.{0} ⋙
  Sheaf.functorH.{0,0} (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology 0)).obj F) := by
  let C := TauCeti.Compactification.ofHom j.immersion j.toBase (f := f) (Over.w j.obj.hom)
  let W := C.baseChange (specAlgebraMap k Ω)
  let G := (arithmeticPullback (pullback.fst f (specAlgebraMap k Ω)) (ModuleCat.{0} R)).obj F
  have z := compactDegreeZero W.j (exists_boundary_specialization W nonproper) G
    (arithmeticPullback_locallyConstant _ _ F lisse)
  let U := sheafCompose W.Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
  let e := (arithmeticPullbackForget (R := R) (fieldBaseChangeProj (Over.mk j.toBase) Ω)).app ((extensionByZero j.immersion R).obj F) ≪≫
    U.mapIso ((extensionByZeroArithmeticIso (C.isPullback_baseChange (specAlgebraMap k Ω)) R).app F)
  let a := (Sheaf.functorH.{0,0} W.Xbar.smallEtaleTopology 0).mapIso e
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro x y
  apply a.addCommGroupIsoToAddEquiv.injective
  exact z.elim _ _

/-- On the same fibre the actual rational inverse limit has vanishing degree zero.
Local trivializations can vary freely with the precision. -/
theorem smallGeometricCompactDegreeZero_of_locallyConstant
    [PreirreducibleSpace (pullback f (specAlgebraMap k Ω) : Scheme.{0})]
    (nonproper : ¬ IsProper (pullback.snd f (specAlgebraMap k Ω))) (ℓ : ℕ) [Fact ℓ.Prime]
    (S : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))
    (lisse : ∀ i, ∃ P, (S.obj i).IsLocallyConstantIn _ P) :
    Subsingleton (smallGeometricCompactRational Ω f j ℓ 0 S) := by
  let D : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ] := S ⋙ extensionByZero j.immersion ℤ_[ℓ] ⋙ realizedLinearFunctor ℤ_[ℓ] (arithmeticPullback (fieldBaseChangeProj (Over.mk j.toBase) Ω) AddCommGrpCat.{0} ⋙
  Sheaf.functorH.{0,0} (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology 0)
  have levels (i : ℕᵒᵖ) : IsZero (D.obj i) := by
    obtain ⟨P, hP⟩ := lisse i
    exact geometricCompactDegreeZero_level Ω f j nonproper ℤ_[ℓ] (S.obj i) (P := P) hP
  have zero : IsZero (limit D) :=
    (IsZero.iff_id_eq_zero _).mpr (limit.hom_ext fun i ↦ (levels i).eq_of_tgt _ _)
  apply ModuleCat.isZero_iff_subsingleton.mp
  exact (ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map_isZero
    ((ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]).map_isZero zero)

end DimensionGrowth.Deligne
