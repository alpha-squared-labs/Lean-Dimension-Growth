/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCycles

/-! SGA 7 I, Exposé I, §2. Detect vanishing cycles by the specialization map
on the complex of geometric stalks. -/

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {X U Z : Scheme.{0}} (j : U ⟶ X) (i : Z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z)
local notation "P" => (Scheme.pointSmallEtale z).sheafFiber (A := ModuleCat.{0} R)

/-- If the specialization on the actual stalk complexes is a quasi-isomorphism,
every geometric stalk of RΦ at this point vanishes, including degrees −1 and 0. -/
theorem vanishingStalk_zero_of_specialization_quasiIso
    (ac : QuasiIso (((P).mapHomologicalComplex (.up ℤ)).map (specialization j i F))) (q : ℤ) :
    IsZero ((P).obj ((vanishing j i F).homology q)) := by
  have : (P).Additive := (P).additive_of_preserves_binary_products
  let a := specialization j i F
  let b := ((P).mapHomologicalComplex (.up ℤ)).map a
  let C := ModuleCat.{0} R
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle b)
  have iso : IsIso T.mor₁ := (DerivedCategory.isIso_Q_map_iff_quasiIso C b).2 ac
  have zero := (Triangle.isZero₃_iff_isIso₁ T (DerivedCategory.mappingCone_triangle_distinguished b)).2 iso
  let H := DerivedCategory.homologyFunctor C q
  let e : (P).obj ((vanishing j i F).homology q) ≅ H.obj T.obj₃ :=
    (((vanishing j i F).sc q).mapHomologyIso (P)).symm ≪≫
    (homologyFunctor C (.up ℤ) q).mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso a (P)) ≪≫
    ((DerivedCategory.homologyFunctorFactors C q).app _).symm
  exact (H.map_isZero zero).of_iso e

/-- The local acyclicity test at a geometric point only needs the degree-zero
specialization isomorphism and vanishing of the positive nearby stalks.
Negative nearby cohomology vanishes by the actual resolution in nonnegative degrees. -/
theorem vanishingStalk_zero_of_degreeZero_and_positive
    (zero : IsIso (homologyMap (((P).mapHomologicalComplex (.up ℤ)).map (specialization j i F)) 0))
    (positive : ∀ n : ℕ, 0 < n → IsZero ((P).obj ((nearby j i F).homology n))) (q : ℤ) :
    IsZero ((P).obj ((vanishing j i F).homology q)) := by
  apply vanishingStalk_zero_of_specialization_quasiIso j i F z _ q
  let A := (arithmeticPullback i (ModuleCat.{0} R)).obj F
  let L := (single _ (.up ℤ) 0).obj A
  let K := nearby j i F
  have nonnegative : K.IsStrictlyGE 0 := by
    let G := arithmeticPullback j (ModuleCat.{0} R)
    let B := EtaleSpecialization.directImageComplex j (G.obj F)
    have : B.IsStrictlyGE 0 := by unfold B EtaleSpecialization.directImageComplex; infer_instance
    apply (CochainComplex.isStrictlyGE_iff _ _).mpr
    intro t ht
    exact (arithmeticPullback i (ModuleCat.{0} R)).map_isZero (B.isZero_of_isStrictlyGE 0 t ht)
  constructor
  intro t
  by_cases h : t = 0
  · subst t
    exact (quasiIsoAt_iff_isIso_homologyMap _ 0).mpr zero
  · have s := ((P).map_isZero (isZero_single_obj_homology (.up ℤ) 0 A t h)).of_iso ((L.sc t).mapHomologyIso (P))
    have k : IsZero ((P).obj (K.homology t)) := by
      by_cases ht : t < 0
      · exact (P).map_isZero (K.isZero_of_isGE 0 t ht)
      · lift t to ℕ using le_of_not_gt ht
        exact positive t (by omega)
    let J := (P).mapHomologicalComplex (.up ℤ)
    exact (quasiIsoAt_iff_exactAt (J.map (specialization j i F)) t
      ((exactAt_iff_isZero_homology (J.obj L) t).mpr s)).mpr
      ((exactAt_iff_isZero_homology (J.obj K) t).mpr (k.of_iso ((K.sc t).mapHomologyIso (P))))

end DimensionGrowth.EtaleNearbyCycles
