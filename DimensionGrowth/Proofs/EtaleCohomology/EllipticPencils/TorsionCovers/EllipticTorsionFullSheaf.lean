/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionSheaf
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwoAdicTate
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Sites.Limits

/-! The entire finite torsion layer on the small étale site, including the
identity section. Successive layers are disjoint unions of the old layer
and the new primitive cover. Their stalk transitions are multiplication by two. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open DimensionGrowth.EllipticArtinSchreier (TwoLevel)
open scoped Classical
namespace DimensionGrowth.EllipticHalving

scoped instance {S : Scheme.{0}} (X Y : Sheaf S.smallEtaleTopology Type) :
    HasColimit (pair X Y) :=
  @HasColimitsOfShape.has_colimit (Discrete WalkingPair) _ _ _
    Sheaf.instHasColimitsOfShape (pair X Y)

variable {S : Scheme.{0}} (Φ : S.smallEtaleTopology.Point.{0})
  (X Y : Sheaf S.smallEtaleTopology Type)

def stalkSum : Φ.sheafFiber.obj (X ⨿ Y) ≃ Φ.sheafFiber.obj X ⊕ Φ.sheafFiber.obj Y :=
  ((asIso (coprodComparison Φ.sheafFiber X Y)).symm ≪≫ Types.binaryCoproductIso _ _).toEquiv

private theorem stalkSum_inl (x : Φ.sheafFiber.obj X) :
    stalkSum Φ X Y (Φ.sheafFiber.map (coprod.inl (X := X) (Y := Y)) x) = .inl x := by
  change ((Φ.sheafFiber.map coprod.inl) ≫ inv (coprodComparison Φ.sheafFiber X Y) ≫
    (Types.binaryCoproductIso _ _).hom) x = _
  rw [map_inl_inv_coprodComparison_assoc, Types.binaryCoproductIso_inl_comp_hom]
  rfl

private theorem stalkSum_inr (x : Φ.sheafFiber.obj Y) :
    stalkSum Φ X Y (Φ.sheafFiber.map (coprod.inr (X := X) (Y := Y)) x) = .inr x := by
  change ((Φ.sheafFiber.map coprod.inr) ≫ inv (coprodComparison Φ.sheafFiber X Y) ≫
    (Types.binaryCoproductIso _ _).hom) x = _
  rw [map_inr_inv_coprodComparison_assoc, Types.binaryCoproductIso_inr_comp_hom]
  rfl

private theorem stalkDesc_inl {Z : Sheaf S.smallEtaleTopology Type} (l : X ⟶ Z) (r : Y ⟶ Z)
    (x : Φ.sheafFiber.obj X) :
    Φ.sheafFiber.map (coprod.desc l r) (Φ.sheafFiber.map (coprod.inl (X := X) (Y := Y)) x) =
      Φ.sheafFiber.map l x := by
  change (Φ.sheafFiber.map coprod.inl ≫ Φ.sheafFiber.map (coprod.desc l r)) x = _
  rw [← Functor.map_comp, coprod.inl_desc]

private theorem stalkDesc_inr {Z : Sheaf S.smallEtaleTopology Type} (l : X ⟶ Z) (r : Y ⟶ Z)
    (y : Φ.sheafFiber.obj Y) :
    Φ.sheafFiber.map (coprod.desc l r) (Φ.sheafFiber.map (coprod.inr (X := X) (Y := Y)) y) =
      Φ.sheafFiber.map r y := by
  change (Φ.sheafFiber.map coprod.inr ≫ Φ.sheafFiber.map (coprod.desc l r)) y = _
  rw [← Functor.map_comp, coprod.inr_desc]

variable {R : Type} [CommRing R] [Nontrivial R] (a b c i : R) (half : 2*i=1)
  (smooth : (curve a b c).IsElliptic)

local notation "Sh" => Sheaf (Scheme.smallEtaleTopology (Spec (CommRingCat.of R))) Type
local notation "P" => primitiveSheaf a b c i half smooth

/-- As a sheaf of sets, the whole (2^n)-torsion layer on the base. -/
def fullSheaf : ℕ → Sh
  | 0 => AffineEtaleStalk.sheaf R R inferInstance
  | n+1 => fullSheaf n ⨿ P n

local notation "T" => fullSheaf a b c i half smooth

/-- The old layers double as before. On the new primitive component,
the ring map is the original map forgetting the last tangent slope. -/
def fullTransition : (n : ℕ) → T (n+1) ⟶ T n
  | 0 => coprod.desc (𝟙 _) (AffineEtaleStalk.sheafMap (inferInstanceAs (Algebra.Etale R R))
      (tower a b c i half smooth 0).etale (Algebra.ofId R _))
  | n+1 => coprod.desc (fullTransition n ≫ coprod.inl)
      (transitionSheaf a b c i half smooth n ≫ coprod.inr)

variable {Ω : Type} [Field Ω] [DecidableEq Ω] [IsSepClosed Ω] [NeZero (2:Ω)] (φ : R →+* Ω)
local notation "Φ" => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom φ))
local notation "A" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (curve (φ a) (φ b) (φ c)))

def zeroStalk : (Φ).sheafFiber.obj (T 0) ≃ TwoLevel A 0 where
  toFun _ := 0
  invFun _ := (AffineEtaleStalk.stalkOver R R inferInstance φ).symm ⟨φ, RingHom.comp_id _⟩
  left_inv x := by
    let e := AffineEtaleStalk.stalkOver R R inferInstance φ
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (e x).property.symm
  right_inv x := Subtype.ext (by simpa using (AddSubgroup.torsionBy.nsmul_iff.mp x.property).symm)

def includeLevel {G : Type} [AddCommGroup G] {n : ℕ} (x : TwoLevel G n) :
    TwoLevel G (n+1) :=
  ⟨x.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [pow_succ', mul_smul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, smul_zero])⟩

def splitLevel (G : Type) [AddCommGroup G] (n : ℕ) :
    (TwoLevel G n ⊕ {Q : G // (2^(n+1):ℕ) • Q=0 ∧ (2^n:ℕ) • Q≠0}) ≃ TwoLevel G (n+1) where
  toFun := Sum.elim includeLevel (fun x ↦ ⟨x.val, AddSubgroup.torsionBy.nsmul_iff.mpr x.property.1⟩)
  invFun x := if h : (2^n:ℕ) • x.val = 0 then .inl ⟨x.val, AddSubgroup.torsionBy.nsmul_iff.mpr h⟩
    else .inr ⟨x.val, AddSubgroup.torsionBy.nsmul_iff.mp x.property, h⟩
  left_inv := by
    rintro (x | x)
    · dsimp only [Sum.elim_inl, includeLevel]
      rw [dite_eq_left (AddSubgroup.torsionBy.nsmul_iff.mp x.property)]
    · dsimp only [Sum.elim_inr]
      rw [dite_eq_right x.property.2]
  right_inv x := by
    dsimp only
    split <;> rfl

/-- The comparison on the whole stalk uses the affine coordinates of
the appropriate primitive component for every nonidentity point. -/
def fullStalk : (n : ℕ) → (Φ).sheafFiber.obj (T n) ≃ TwoLevel A n
  | 0 => zeroStalk a b c i half smooth φ
  | n+1 => (stalkSum (Φ) (T n) (P n)).trans <|
      ((fullStalk n).sumCongr (primitiveStalk a b c i half smooth φ n)).trans (splitLevel A n)

theorem fullStalk_zero (x : (Φ).sheafFiber.obj (T 0)) : (fullStalk a b c i half smooth φ 0 x).val = 0 := rfl

theorem fullStalk_inl (n : ℕ) (x : (Φ).sheafFiber.obj (T n)) :
    (fullStalk a b c i half smooth φ (n+1) ((Φ).sheafFiber.map (coprod.inl (Y := P n)) x)).val =
      (fullStalk a b c i half smooth φ n x).val := by
  let e := ((fullStalk a b c i half smooth φ n).sumCongr (primitiveStalk a b c i half smooth φ n)).trans
    (splitLevel A n)
  exact congrArg (fun z ↦ (e z).val) (stalkSum_inl (Φ) (T n) (P n) x)

theorem fullStalk_inr (n : ℕ) (x : (Φ).sheafFiber.obj (P n)) :
    (fullStalk a b c i half smooth φ (n+1) ((Φ).sheafFiber.map (coprod.inr (X := T n)) x)).val =
      (primitiveStalk a b c i half smooth φ n x).val := by
  let e := ((fullStalk a b c i half smooth φ n).sumCongr (primitiveStalk a b c i half smooth φ n)).trans
    (splitLevel A n)
  exact congrArg (fun z ↦ (e z).val) (stalkSum_inr (Φ) (T n) (P n) x)

/-- Every stalk point is on one of the two specified components.
The inclusions are those of the original sheaves. -/
theorem fullStalk_cases (n : ℕ) (x : (Φ).sheafFiber.obj (T (n+1))) :
    (∃ y : (Φ).sheafFiber.obj (T n), (Φ).sheafFiber.map (coprod.inl (Y := P n)) y = x) ∨
    (∃ y : (Φ).sheafFiber.obj (P n), (Φ).sheafFiber.map (coprod.inr (X := T n)) y = x) := by
  let e := stalkSum (Φ) (T n) (P n)
  cases h : e x with
  | inl y => exact Or.inl ⟨y, e.injective ((stalkSum_inl ..).trans h.symm)⟩
  | inr y => exact Or.inr ⟨y, e.injective ((stalkSum_inr ..).trans h.symm)⟩

theorem fullStalk_transition (n : ℕ) (x : (Φ).sheafFiber.obj (T (n+1))) :
    (fullStalk a b c i half smooth φ n ((Φ).sheafFiber.map (fullTransition a b c i half smooth n) x)).val =
      (2:ℕ) • (fullStalk a b c i half smooth φ (n+1) x).val := by
  induction n with
  | zero =>
    have h := AddSubgroup.torsionBy.nsmul_iff.mp (fullStalk a b c i half smooth φ 1 x).property
    rw [fullStalk_zero]
    simpa only [pow_one] using h.symm
  | succ n ih =>
    obtain ⟨y,rfl⟩ | ⟨y,rfl⟩ := fullStalk_cases a b c i half smooth φ (n+1) x
    · rw [fullStalk_inl, fullTransition]
      erw [stalkDesc_inl, Functor.map_comp]
      exact (fullStalk_inl ..).trans (ih y)
    · rw [fullStalk_inr, fullTransition]
      erw [stalkDesc_inr, Functor.map_comp]
      exact (fullStalk_inr ..).trans (primitiveStalk_transition ..)

end DimensionGrowth.EllipticHalving
