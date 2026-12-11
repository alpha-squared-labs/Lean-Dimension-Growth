/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorTransform
public import Mathlib.RingTheory.PolynomialAlgebra
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTripleCoordinates
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! Polynomial coordinates on the actual product of two one-dimensional
vector spaces. The first projection is the input and the second the frequency. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Blowup Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k]
local notation "A" => Polynomial k
local notation "S" => Polynomial (Polynomial k)
local notation "V" => MvPolynomial (Fin 1) k
local notation "u" => MvPolynomial.uniqueAlgEquiv k (Fin 1)
local notation "f" => fourierVectorBase k 1
local notation "p₁" => pullback.fst (f) (f)
local notation "p₂" => pullback.snd (f) (f)
local notation "a" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Polynomial.C : k →+* (A))))
local notation "b" => Spec.map (CommRingCat.ofHom (Polynomial.C : (A) →+* (S)))

/-- Evaluation of the single vector coordinate at the polynomial variable. -/
@[expose] def vectorLine_coordinateIso : Spec (.of (A)) ≅ Spec (.of (V)) :=
  Scheme.Spec.mapIso (u).toRingEquiv.toCommRingCatIso.op
local notation "l" => vectorLine_coordinateIso k

private theorem line_over : (l).hom ≫ (f) = affineLineStructureMap k := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (fun c => (u).commutes c))

-- The two algebra structures have the same source and target types.
-- Give both explicitly in the polynomial base-change instance.
private theorem affine_square : IsPullback (b) (a) (affineLineStructureMap k) (affineLineStructureMap k) := by
  let outer : Algebra (A) (S) := Polynomial.algebra k (A)
  let inner : Algebra (A) (S) := AddMonoidAlgebra.algebra
  have outerTower : @IsScalarTower k (A) (S) _ (@Algebra.toSMul _ _ _ _ outer) _ := by
    refine @IsScalarTower.of_algebraMap_eq k (A) (S) _ _ _ _ outer _ fun c => ?_
    change Polynomial.C (Polynomial.C c) = Polynomial.mapRingHom Polynomial.C (Polynomial.C c)
    simp
  have innerTower : @IsScalarTower k (A) (S) _ (@Algebra.toSMul _ _ _ _ inner) _ :=
    @IsScalarTower.of_algebraMap_eq k (A) (S) _ _ _ _ inner _ fun _ => rfl
  have baseChange : @Algebra.IsPushout k (A) _ _ _ (A) (S) _ _ _ inner outer _ outerTower innerTower := inferInstance
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (@CommRingCat.isPushout_of_isPushout k (A) (A)
    (S) _ _ _ _ _ inner _ outer _ outerTower innerTower baseChange)

/-- The two indicated projections exhibit the polynomial plane as the
Cartesian product in the definition of the one-dimensional vector transform. -/
theorem vectorLine_coordinateSquare : IsPullback ((a) ≫ (l).hom) ((b) ≫ (l).hom) (f) (f) := by
  exact (affine_square k).flip.of_iso (Iso.refl _) (l) (l) (Iso.refl _) (by simp) (by simp)
    (by simp [line_over]) (by simp [line_over])

/-- The polynomial Fourier plane is the vector fibre product. -/
@[expose] def vectorLine_planeIso := (vectorLine_coordinateSquare k).isoPullback
local notation "z" => vectorLine_planeIso k
local notation "γ₁" => (Polynomial.mapRingHom (Polynomial.C : k →+* (A))).comp (u).toRingHom
local notation "γ₂" => (Polynomial.C : (A) →+* (S)).comp (u).toRingHom
local notation "ι" => specHomRingHom (𝟙 (Spec (.of (S))))


theorem vectorLine_input : (z).hom ≫ (p₁) = (a) ≫ (l).hom := IsPullback.isoPullback_hom_fst _
theorem vectorLine_frequency : (z).hom ≫ (p₂) = (b) ≫ (l).hom := IsPullback.isoPullback_hom_snd _

/-- The vector dot product on this plane is the actual map given by xy. -/
theorem vectorLine_pairing : (z).hom ≫ fourierVectorPairing k 1 =
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k)
      ((Polynomial.X : S) * Polynomial.C (Polynomial.X : A))).toRingHom) := by
  apply hom_ext_of_specHomRingHom
  apply Polynomial.ringHom_ext
  · intro c
    have hs : specHomRingHom (fourierVectorPairing k 1) = _ := specHomRingHom_toSpecΓ_comp_specMap _
    rw [specHomRingHom_comp_apply,hs]
    simp only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,structureRingHom,
      ← specHomRingHom_comp_apply,vectorLine_input,
      specHomRingHom_comp_specMap,specHomRingHom_specMap,RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.aeval_C]
    change specHomRingHom ((a) ≫ Spec.map (CommRingCat.ofHom (u).toRingHom)) _ = _
    rw [← Spec.map_comp]
    change (specHomRingHom (Spec.map (CommRingCat.ofHom (γ₁)))) _ = _
    rw [specHomRingHom_specMap]
    change (ι) ((Polynomial.mapRingHom Polynomial.C) ((u) (algebraMap k (V) c))) = _
    rw [(u).commutes]
    change (ι) ((Polynomial.C c).map Polynomial.C) = (ι) (Polynomial.C (Polynomial.C c))
    rw [Polynomial.map_C]
  · change affineLineCoordinate k ((z).hom ≫ fourierVectorPairing k 1) = _
    rw [fourierVectorPairing_coordinate,Fin.sum_univ_one,vectorLine_input,vectorLine_frequency]
    change specHomRingHom ((a) ≫ Spec.map (CommRingCat.ofHom (u).toRingHom)) _ *
      specHomRingHom ((b) ≫ Spec.map (CommRingCat.ofHom (u).toRingHom)) _ = _
    rw [← Spec.map_comp,← Spec.map_comp]
    change specHomRingHom (Spec.map (CommRingCat.ofHom (γ₁))) _ * specHomRingHom (Spec.map (CommRingCat.ofHom (γ₂))) _ = _
    simp only [specHomRingHom_specMap,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe,Polynomial.aeval_X,map_mul]
    have hx : (u) (MvPolynomial.X (0 : Fin 1)) = Polynomial.X := MvPolynomial.eval₂_X .. 
    change (ι) (((u) (MvPolynomial.X (0 : Fin 1))).map Polynomial.C) *
      (ι) (Polynomial.C ((u) (MvPolynomial.X (0 : Fin 1)))) = _
    rw [hx,Polynomial.map_X]

end DimensionGrowth.Fourier
