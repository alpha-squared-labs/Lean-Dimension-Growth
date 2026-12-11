/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteCompactRows
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteEtaleAdicShriek
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageTopGysinMorphismShriek
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicFiniteEtaleDirectImageRealizable
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekEnd

/-! Weil II at the relative-dimension-zero stage of the weight induction.
The finite étale direct image carries the real companion in degree zero.
All higher compact direct images vanish integrally. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.LAdicTower AlgebraicGeometry
  AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius Opposite
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 8000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleDirectImage_preservesFiniteColimits_of_isIntegralHom

variable (B : BigEtaleSite.{0}) {X Y : B.Scheme} [IsNoetherian X.obj] [IsNoetherian Y.obj]
  (g : X ⟶ Y) [IsFinite (B.inclusion.map g)] [Etale (B.inclusion.map g)]
  (J : CompactificationOf (Over.mk (B.inclusion.map g))) (G : LAdicSheaf.{0,1} B X 2)
local notation "F" => LAdicSheaf.flatModel B 2 G
local notation "D" => LAdicSheaf.padicTower B X 2 (F)
local notation "row" i:arg => LAdicSheaf.higherDirectImageShriek B 2 g J G (i)
local notation "push" => etaleModuleDirectImage.{0,0} ℤ_[2] (B.inclusion.map g)
local notation "lc" h:arg => LAdicSheaf.isFiniteTypeLocallyConstant_level_of_isLisse (F)
  (LAdicSheaf.isLisse_flatModel B 2 G (h))

/-- The stable-image construction does not change any level of the
finite degree-zero row, since finite direct image preserves epimorphisms. -/
def finiteEtale_compactZeroTowerIso :
    LAdicSheaf.padicTower B Y 2 (row 0) ≅ (D) ⋙ (push) := by
  have noeth : IsNoetherian (B.inclusion.obj Y) := ‹IsNoetherian Y.obj›
  let : CompactSpace (B.inclusion.obj Y) := noeth.toCompactSpace
  let : QuasiSeparatedSpace (B.inclusion.obj Y) := @IsLocallyNoetherian.quasiSeparatedSpace _ noeth.toIsLocallyNoetherian
  let T := LAdicSheaf.lowerShriekTower B 2 g J G 0
  let compare : T ≅ (D) ⋙ (push) := finite_compactRowZeroIso (B.inclusion.map g) J (D)
    (fun n ↦ ⟨2^(n.unop+1),by positivity,LAdicSheaf.padicTower_annihilated B X 2 (F) n.unop⟩)
  have sur {n m : ℕ} (h : n ≤ m) : Epi (towerMap T h) := by
    have : Epi (towerMap (D) h) := (LAdicSheaf.padicTower_isStrict B X 2 (F)).towerMap_epi h
    let φ := (homOfLE h).op
    have ep : Epi (((D) ⋙ (push)).map φ) := (push).map_epi (towerMap (D) h)
    change Epi (T.map φ)
    rw [← NatIso.naturality_1 compare.symm φ]
    exact epi_comp' (inferInstanceAs (Epi (compare.app (op m)).hom))
      (epi_comp' ep (inferInstanceAs (Epi (compare.app (op n)).inv)))
  let h := LAdicSheaf.higherDirectImageShriekCondition_of_lowerShriekConstructibilityInput
    B 2 g J (lowerShriekConstructibilityInput B) G 0
  let := h.fst
  let L := LAdicSheaf.lowerShriekTowerLES B 2 g J G 0
  have (n : ℕᵒᵖ) : IsIso (L.stableImageι.app n) := by
    have epi := sur (show n.unop ≤ n.unop + L.shift + 1 by omega)
    have : Epi (L.stableImageRetraction n.unop ≫ L.stableImageι.app n) := by
      rw [L.stableImageRetraction_ι]
      exact epi
    have := epi_of_epi (L.stableImageRetraction n.unop) (L.stableImageι.app n)
    have : Mono (L.stableImageι.app n) := inferInstanceAs (Mono (L.stableImageSub n.unop).arrow)
    exact isIso_of_mono_of_epi _
  have := NatIso.isIso_of_isIso_app L.stableImageι
  exact LAdicSheaf.padicTowerHigherDirectImageShriekIso B 2 g J G 0 h ≪≫ asIso L.stableImageι ≪≫ compare

/-- The actual degree-zero compact direct-image sheaf is integrally
isomorphic to the finite étale direct image of the canonical flat model. -/
def finiteEtale_compactZeroIso (lisse : G.IsLisse) :
    (row 0) ≅ SmallEtale.LAdicSheaf.directImage g (F) (lc lisse) := by
  let e := finiteEtale_compactZeroTowerIso B g J G ≪≫
    (LAdicSheaf.padicTowerFiniteEtaleDirectImageIso 2 g (F) (lc lisse)).symm
  exact ⟨LAdicSheaf.homOfPadicTower e.hom,LAdicSheaf.homOfPadicTower e.inv,
    by rw [← LAdicSheaf.homOfPadicTower_comp,e.hom_inv_id,LAdicSheaf.homOfPadicTower_id],
    by rw [← LAdicSheaf.homOfPadicTower_comp,e.inv_hom_id,LAdicSheaf.homOfPadicTower_id]⟩

/-- Every higher compact direct image on the finite étale chart is
zero as an adic sheaf, in addition to the vanishing of its individual levels. -/
theorem finiteEtale_compactPositive_isZero (i : ℕ) : IsZero (row (i+1)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply LAdicSheaf.hom_ext_of_padicLevelMap
  intro n
  apply (SmallEtale.sheafEquiv B Y.obj Y.property (ModuleCat.{1} ℤ_[2])).functor.map_injective
  exact (Fourier.quasiFinite_adicShriek_padicLevel_isZero B g J G (i+1) (Nat.succ_pos i) n).eq_of_src _ _

variable {k : Type} [Field k] [Fintype k] (f : Y.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (ι : ℚ_[2] →+* ℂ)

private theorem stalk_subsingleton_of_isZero (R : LAdicSheaf.{0,1} B Y 2) (zero : IsZero R)
    (y : Y.obj) : Subsingleton (LAdicSheaf.rationalStalkLeft B Y 2 R (geometricPointAt Y.obj y)) := by
    have triv : (1 : End R) = 0 := End.ext (zero.eq_of_src _ _)
    have h := congrArg (LAdicSheaf.rationalStalkEndRingHom R (geometricPointAt Y.obj y)) triv
    rw [map_one,map_zero] at h
    exact ⟨fun a b ↦ (show a = 0 from LinearMap.congr_fun h a).trans
        (show b = 0 from LinearMap.congr_fun h b).symm⟩

/-- A lisse realizable input gives a lisse realizable sheaf in every
compact direct-image degree on the whole finite étale chart. -/
theorem finiteEtale_compactRows_lisseRealizable (lisse : G.IsLisse)
    (real : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G ι) (i : ℕ) :
    (row i).IsLisse ∧ LAdicSheaf.IsIotaRealizable B Y 2 f (row i) ι := by
  have hl := Fourier.finiteEtale_adicShriek_isLisse B g J G lisse i
  refine ⟨hl,?_⟩
  cases i with
  | zero =>
    have hr : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) (F) ι := by
      obtain ⟨C,hC,w⟩ := real
      refine ⟨C,hC,fun y n hn ↦ ?_⟩
      rw [LAdicSheaf.trace_rationalStalkFrobenius_pow_flatModel B 2 G y.val _ n hn]
      exact w y n hn
    let e := finiteEtale_compactZeroIso B g J G lisse
    obtain ⟨C,hC,w⟩ := (LAdicSheaf.isIotaRealizable_iff_charpoly B Y 2 f _ ι).mp
      (LAdicSheaf.IsIotaRealizable.directImage g (F) (lc lisse) f hr)
    apply (LAdicSheaf.isIotaRealizable_iff_charpoly B Y 2 f _ ι).mpr
    refine ⟨C,hC,fun y j ↦ ?_⟩
    have hy : Finite (Y.obj.residueField y.val) := finite_residueField f y.val y.property
    have eq := LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny B Y 2 e.hom e.inv 0
      (by simp) (by simp) (frobeniusPointHom Y.obj y.val)
    change (LAdicSheaf.rationalStalkFrobenius B Y 2 _ y.val _).charpoly = _ at eq
    rw [eq]
    exact w y j
  | succ i =>
    let R := (row (i+1))
    have zero := finiteEtale_compactPositive_isZero B g J G i
    refine ⟨R,hl,fun y n hn ↦ ?_⟩
    have := stalk_subsingleton_of_isZero B R zero y.val
    have hz : LAdicSheaf.rationalStalkFrobenius B Y 2 R y.val (finite_residueField f y.val y.property) ^ n = 0 :=
      Subsingleton.elim _ _
    change ι (LinearMap.trace _ _ _ + LinearMap.trace _ _ _) ∈ _
    rw [hz]
    simp

/-- The arithmetic weight and realizability conclusions of the induction
hold in every degree for the actual finite étale compact direct image. -/
theorem finiteEtale_compactRows_weightLocus
    (q : ℕ) (w : ℤ) (lisse : G.IsLisse)
    (mix : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 (B.inclusion.map g ≫ f) G q ι w)
    (real : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G ι) (r : ℕ) :
    let R := LAdicSheaf.higherDirectImageShriekFamily B 2 g J G r
    R.IsLisse ∧ LAdicSheaf.IsIotaRealizable B Y 2 f R ι ∧
      LAdicSheaf.IsPointwiseMixedOfWeightLE B Y 2 f R q ι (w+r) := by
  obtain ⟨hl,hr⟩ := finiteEtale_compactRows_lisseRealizable B g J G f ι lisse real r
  refine ⟨hl,hr,?_⟩
  cases r with
  | zero =>
    have flat : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 (B.inclusion.map g ≫ f) (F) q ι w := by
      intro y z hz
      have hx : Finite (X.obj.residueField y.val) := finite_residueField (B.inclusion.map g ≫ f) y.val y.property
      have eq := LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny B X 2
        (LAdicSheaf.toTorsionFreeModel G (LAdicSheaf.torsionBound G))
        (LAdicSheaf.fromTorsionFreeModel G (LAdicSheaf.torsionBound G)) (LAdicSheaf.torsionBound G)
        (LAdicSheaf.toTorsionFreeModel_comp_fromTorsionFreeModel G _)
        (LAdicSheaf.fromTorsionFreeModel_comp_toTorsionFreeModel G _) (frobeniusPointHom X.obj y.val)
      change (LAdicSheaf.rationalStalkFrobenius B X 2 G y.val _).charpoly =
        (LAdicSheaf.rationalStalkFrobenius B X 2 (F) y.val _).charpoly at eq
      exact mix y z (eq ▸ hz)
    have target := LAdicSheaf.IsPointwiseMixedOfWeightLE.directImage g (F) (lc lisse) f flat
    simp only [Nat.cast_zero,add_zero]
    intro y z hz
    let e := finiteEtale_compactZeroIso B g J G lisse
    have hy : Finite (Y.obj.residueField y.val) := finite_residueField f y.val y.property
    have eq := LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny B Y 2 e.hom e.inv 0
      (by simp) (by simp) (frobeniusPointHom Y.obj y.val)
    change (LAdicSheaf.rationalStalkFrobenius B Y 2 (row 0) y.val _).charpoly =
      (LAdicSheaf.rationalStalkFrobenius B Y 2 _ y.val _).charpoly at eq
    exact target y z (eq ▸ hz)
  | succ i =>
    intro y z hz
    let R := (row (i+1))
    have := stalk_subsingleton_of_isZero B R (finiteEtale_compactPositive_isZero B g J G i) y.val
    let φ := LAdicSheaf.rationalStalkFrobenius B Y 2 R y.val (finite_residueField f y.val y.property)
    have eq : φ = 1 := Subsingleton.elim _ _
    change ((φ.charpoly.map ι).IsRoot z) at hz
    have rank : Module.finrank ℚ_[2] (LAdicSheaf.rationalStalkLeft B Y 2 R (geometricPointAt Y.obj y.val)) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [eq,LinearMap.charpoly_one,rank,pow_zero,Polynomial.map_one] at hz
    exact False.elim (one_ne_zero (by simpa only [Polynomial.IsRoot,Polynomial.eval_one] using hz))

omit [AlgebraicGeometry.IsNoetherian Y.obj] in
/-- The same conclusions hold after any further open base change,
with the pulled-back original coefficient and any compactification there. -/
theorem finiteEtale_compactRows_openBaseChange
    (q : ℕ) (w : ℤ) (lisse : G.IsLisse)
    (mix : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 (B.inclusion.map g ≫ f) G q ι w)
    (real : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G ι)
    {V U : B.Scheme} [IsNoetherian V.obj] [IsNoetherian U.obj]
    (j : V ⟶ Y) [IsOpenImmersion (B.inclusion.map j)] (u : U ⟶ X) (h : U ⟶ V)
    (square : IsPullback (B.inclusion.map u) (B.inclusion.map h) (B.inclusion.map g) (B.inclusion.map j))
    (L : CompactificationOf (Over.mk (B.inclusion.map h))) (r : ℕ) :
    let R := LAdicSheaf.higherDirectImageShriek B 2 h L (LAdicSheaf.inverseImage u G) r
    R.IsLisse ∧ LAdicSheaf.IsIotaRealizable B V 2 (B.inclusion.map j ≫ f) R ι ∧
      LAdicSheaf.IsPointwiseMixedOfWeightLE B V 2 (B.inclusion.map j ≫ f) R q ι (w+r) := by
  have : IsOpenImmersion (B.inclusion.map u) := MorphismProperty.of_isPullback square.flip inferInstance
  have : IsFinite (B.inclusion.map h) := MorphismProperty.of_isPullback square inferInstance
  have : Etale (B.inclusion.map h) := MorphismProperty.of_isPullback square inferInstance
  have closed := mem_closedPoints_of_isOpenImmersion (B.inclusion.map u) (B.inclusion.map g ≫ f)
  have eq : B.inclusion.map u ≫ B.inclusion.map g ≫ f = B.inclusion.map h ≫ B.inclusion.map j ≫ f := by
    rw [← Category.assoc,square.w,Category.assoc]
  apply finiteEtale_compactRows_weightLocus B h L (LAdicSheaf.inverseImage u G) (B.inclusion.map j ≫ f) ι q w
    (lisse.inverseImage u) _ (LAdicSheaf.IsIotaRealizable.inverseImage 2 (B.inclusion.map g ≫ f) u real closed) r
  intro y z hz
  obtain ⟨v,le,norm⟩ := LAdicSheaf.IsPointwiseMixedOfWeightLE.inverseImage X 2 u (B.inclusion.map g ≫ f) mix closed y z hz
  exact ⟨v,le,by simpa only [eq] using norm⟩

end DimensionGrowth.Deligne
