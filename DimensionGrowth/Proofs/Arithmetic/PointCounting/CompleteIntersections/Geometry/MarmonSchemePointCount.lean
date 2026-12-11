/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FiniteEtaleSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusTwistStalk
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-! Rational sections in the finite-coefficient trace formula on the
arithmetic projective fibre, counted by homogeneous-coordinate lines. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon
open EtaleSiteComparison
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

private abbrev fixedBaseSections {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
    (Y : Over (Spec (.of k))) (p e : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^e) :=
  {s : EtaleSections (pullback.snd Y.hom (specAlgebraMap k Ω)) //
    s.val = s.val ≫ geometricFrobeniusBaseChange Y Ω p e card}

/-- Descent of a geometric point through its residue field. An embedding
fixed by the arithmetic Frobenius takes all its values in the base field. -/
private theorem descendSection {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (σ : Ω ≃ₐ[k] Ω) (power : ∀ t, σ t = t ^ Fintype.card k)
    (a : Spec (.of Ω) ⟶ X) (ha : a ≫ f = specAlgebraMap k Ω)
    (fixed : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = a) :
    ∃ x : EtaleSections f, specAlgebraMap k Ω ≫ x.val = a := by
  obtain ⟨⟨y,ι⟩,rfl⟩ := (Scheme.SpecToEquivOfField Ω X).symm.surjective a
  simp only [Scheme.SpecToEquivOfField_symm_apply] at ha fixed ⊢
  have hk := (fromSpecResidueField_comp_eq_iff f Ω y ι).mp ha
  have eq : ι ≫ CommRingCat.ofHom σ.toRingHom = ι := by
    apply sigma_mk_injective (i := y)
    apply (Scheme.SpecToEquivOfField Ω X).symm.injective
    simpa only [Scheme.SpecToEquivOfField_symm_apply,Spec.map_comp,Category.assoc] using fixed
  have onto : Function.Surjective (fieldToResidue f y).hom := by
    intro t
    obtain ⟨c,hc⟩ := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (ι.hom t)).mp
      ((power _).symm.trans (congrArg (fun h ↦ CommRingCat.Hom.hom h t) eq))
    exact ⟨c,ι.hom.injective ((congrArg (fun h ↦ CommRingCat.Hom.hom h c) hk).trans hc)⟩
  let v := RingEquiv.ofBijective (fieldToResidue f y).hom ⟨(fieldToResidue f y).hom.injective,onto⟩
  have val (c : k) : v c = (fieldToResidue f y).hom c := rfl
  refine ⟨⟨Spec.map (CommRingCat.ofHom v.symm.toRingHom) ≫ X.fromSpecResidueField y,?_⟩,?_⟩
  · apply Eq.trans _ (Spec.map_id (CommRingCat.of k))
    apply (fromSpecResidueField_comp_eq_iff f k y _).mpr
    ext c
    exact v.symm_apply_apply c
  · change specAlgebraMap k Ω ≫ Spec.map _ ≫ _ = _
    rw [← Category.assoc,← Spec.map_comp]
    congr 2
    ext t
    change algebraMap k Ω (v.symm t) = ι.hom t
    have h := congrArg (fun h ↦ CommRingCat.Hom.hom h (v.symm t)) hk
    simpa only [CommRingCat.hom_comp,RingHom.comp_apply,CommRingCat.hom_ofHom,← val,v.apply_symm_apply] using h.symm

private def fixedBaseSectionsEquiv {k Ω : Type} [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (Y : Over (Spec (.of k))) (p e : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] (card : Fintype.card k = p^e) :
    fixedBaseSections (Ω := Ω) Y p e card ≃ EtaleSections Y.hom := by
  let σ := arithmeticFrobenius k Ω p e card
  let π := pullback.fst Y.hom (specAlgebraMap k Ω)
  have desc (s : fixedBaseSections (Ω := Ω) Y p e card) : ∃ x : EtaleSections Y.hom,
      specAlgebraMap k Ω ≫ x.val = s.val.val ≫ π := by
    apply descendSection Y.hom σ (arithmeticFrobenius_apply k Ω p e card)
    · dsimp only [π]
      rw [Category.assoc,pullback.condition,← Category.assoc,s.val.property,Category.id_comp]
    · have hΩ := isInCharacteristic_specAlgebraMap k Ω p
      have nat (a : Spec (.of Ω) ⟶ Y.left) : a ≫ (geometricFrobenius Y p e card).left =
          Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a := by
        rw [geometricFrobenius_left_eq_absoluteFrobeniusPow,← absoluteFrobeniusPow_naturality a p hΩ,
          specMap_eq_absoluteFrobeniusPow _ p e hΩ (fun z ↦ by simp [σ,arithmeticFrobenius,iterateFrobenius_def])]
      rw [← nat,Category.assoc,← geometricFrobeniusBaseChange_comp_fst,← Category.assoc,← s.property]
  exact
    { toFun := fun s ↦ (desc s).choose
      invFun := fun x ↦ ⟨⟨rationalPointBaseChangeLift Y Ω x.val x.property,
        rationalPointBaseChangeLift_snd Y Ω x.val x.property⟩,
        (rationalPointBaseChangeLift_comp_geometricFrobeniusBaseChange Y Ω x.val x.property p e card).symm⟩
      left_inv := fun s ↦ Subtype.ext (Subtype.ext (pullback.hom_ext
        ((rationalPointBaseChangeLift_fst Y Ω _ (desc s).choose.property).trans (desc s).choose_spec)
        ((rationalPointBaseChangeLift_snd Y Ω _ (desc s).choose.property).trans s.val.property.symm)))
      right_inv := fun x ↦ by
        have : Epi (specAlgebraMap k Ω) := Flat.epi_of_flat_of_surjective _
        exact Subtype.ext ((cancel_epi (specAlgebraMap k Ω)).mp
          ((desc _).choose_spec.trans (rationalPointBaseChangeLift_fst Y Ω x.val x.property))) }

private def fixedClosedEquivSections {k Ω : Type} [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {X T : Scheme.{0}} {f : X ⟶ Spec (.of k)} {π : T ⟶ X} {b : T ⟶ Spec (.of Ω)} [LocallyOfFiniteType b]
    (sq : IsPullback π b f (specAlgebraMap k Ω))
    (p e : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^e) :
    {x : closedPoints T // baseChangedGeometricFrobenius sq p e card x.val = x.val} ≃
      fixedBaseSections (Ω := Ω) (Over.mk f) p e card := by
  let eT := sq.isoPullback
  let φ := baseChangedGeometricFrobenius sq p e card
  let φ' := geometricFrobeniusBaseChange (Over.mk f) Ω p e card
  have overBase : φ ≫ b = b := sq.lift_snd _ _ _
  have fst : φ' ≫ pullback.fst f (specAlgebraMap k Ω) =
      pullback.fst f (specAlgebraMap k Ω) ≫ (geometricFrobenius (Over.mk f) p e card).left :=
    geometricFrobeniusBaseChange_comp_fst (Over.mk f) Ω p e card
  have snd : φ' ≫ pullback.snd f (specAlgebraMap k Ω) = pullback.snd f (specAlgebraMap k Ω) :=
    geometricFrobeniusBaseChange_comp_snd (Over.mk f) Ω p e card
  have equivariant : φ ≫ eT.hom = eT.hom ≫ φ' := by
    apply pullback.hom_ext
    · simp only [eT,φ,Category.assoc,IsPullback.isoPullback_hom_fst,
        fst,IsPullback.isoPullback_hom_fst_assoc,
        baseChangedGeometricFrobenius,IsPullback.lift_fst]
    · simp only [eT,Category.assoc,IsPullback.isoPullback_hom_snd,snd,overBase]
  let sections : EtaleSections b ≃ EtaleSections (pullback.snd f (specAlgebraMap k Ω)) :=
    { toFun := fun s ↦ ⟨s.val ≫ eT.hom,by rw [Category.assoc,sq.isoPullback_hom_snd,s.property]⟩
      invFun := fun s ↦ ⟨s.val ≫ eT.inv,by rw [Category.assoc,sq.isoPullback_inv_snd,s.property]⟩
      left_inv := fun s ↦ Subtype.ext (by simp)
      right_inv := fun s ↦ Subtype.ext (by simp) }
  apply ((pointEquivClosedPoint b).symm.trans sections).subtypeEquiv
  intro x
  let s := (pointEquivClosedPoint b).symm x
  have point : s.val (IsLocalRing.closedPoint Ω) = x.val :=
    congrArg Subtype.val ((pointEquivClosedPoint b).apply_symm_apply x)
  change φ x.val = x.val ↔ s.val ≫ eT.hom = (s.val ≫ eT.hom) ≫ φ'
  rw [Category.assoc,← equivariant,← Category.assoc,cancel_mono]
  constructor
  · intro h
    exact ext_of_apply_closedPoint_eq b s.property (by rw [Category.assoc,overBase,s.property])
      (by change s.val _ = φ (s.val _); rw [point,h])
  · intro h
    simpa only [Scheme.Hom.comp_apply,← point] using (congrArg (fun m : Spec (.of Ω) ⟶ T ↦ m (IsLocalRing.closedPoint Ω)) h).symm

/-- For every finite field and every homogeneous system, the number of
scheme-valued rational sections appearing in the trace formula equals
the number of lines solving the original equations. -/
theorem projectiveRationalSections_count {k : Type} [Field k] [Fintype k] {n r : ℕ}
    (fs : Fin r → Poly k n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i)) :
    Nat.card (EtaleSections (projectiveProjection k fs ds hom)) = (projectiveLocus fs).ncard := by
  obtain ⟨e,hp,card⟩ := FiniteField.card k (ringChar k)
  let : Fact (ringChar k).Prime := ⟨hp⟩
  let : CharP (Alg k) (ringChar k) := charP_of_injective_algebraMap (algebraMap k (Alg k)).injective _
  let sq := fibreBaseProjection_isPullback (S := Alg k) fs ds hom
  let descent := (fixedClosedEquivSections sq (ringChar k) e card).trans
    (fixedBaseSectionsEquiv (Ω := Alg k) (Over.mk (projectiveProjection k fs ds hom)) (ringChar k) e card)
  exact (Nat.card_congr descent.symm).trans (geometricFibreFixedPoints_count fs ds hom _ _ card)

end DimensionGrowth.Marmon
