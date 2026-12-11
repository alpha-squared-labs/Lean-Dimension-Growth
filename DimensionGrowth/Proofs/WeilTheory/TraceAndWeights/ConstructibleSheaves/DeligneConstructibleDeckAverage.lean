/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleSignedValue
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleJointFactors
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTensorCoordinates

/-! The signed Frobenius retract uses the arithmetic character average
on the actual simultaneous-cover representation, in every degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] Sheaf.monoidalCategory
private theorem splitPairSum {K I : Type} [Field K] [Fintype I]
    {M : Type*} [AddCommGroup M] [Module K M] (w : I → K) (u : I → Module.End K M) (d : Module.End K M) :
    (∑ p : I × Bool, ((if p.2 then -1 else 1) * w p.1) •
      ((if p.2 then d else 1) * u p.1)) = (1-d) * ∑ i, w i • u i := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [sub_eq_add_neg,add_mul,smul_add,add_comm]

private theorem doubledProjector {K : Type} [Field K] {V W : ModuleCat.{1} K}
    (v : V ⟶ W) (a d : V ⟶ V) (p t : W ⟶ W) (q : K) (nz : q ≠ 0)
    (add : a ≫ v = v ≫ (q • p)) (quad : d ≫ v = v ≫ t) :
    ((q*2)⁻¹ • (a ≫ (𝟙 V - d))) ≫ v = v ≫ p ≫ ((2:K)⁻¹ • (𝟙 W-t)) := by
  have h : (𝟙 V-d) ≫ v = v ≫ (𝟙 W-t) := by
    rw [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,quad]
  rw [Linear.smul_comp,Category.assoc,h,← Category.assoc a,add,Linear.comp_smul,Linear.smul_comp,
    smul_smul,Category.assoc,Linear.comp_smul,Linear.comp_smul]
  congr 1
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel₀ nz,mul_one]

variable {k A F Ω : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r s : A)
    (unit : IsUnit s) (two : IsUnit (2:A)) [Field F] [Field Ω] [Algebra F Ω]
    (f : Spec (.of A) ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f)) (d : ℤ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ₀" => Integral k
local notation "T" => EndpointOrthogonality.regularCoefficientDiagram k
local notation "et" => (finiteEtale_fibre k A r).1
local notation "et₂" => (KummerSign.cover_finiteEtale s unit two).1
local notation "U" => siteObject k r (et)
local notation "U₀" => (T) ⋙ permutationValueSheaf (Λ := Λ₀) (U)
local notation "D" => universalPermutationTower (k := k) r
local notation "quad" => KummerSign.permutationSheaf s (et₂) (Λ₀)
local notation "H" => stacksTowerRealization (Ω := Ω) f J d ι ψ
local notation "τ" a:arg => Functor.whiskerLeft (T) (permutationValueDeck (Λ := Λ₀) (U) (siteDeck k r (et) a))
local notation "tw" => tensorCoefficientRight (quad)
local notation "right" => tensorRight (quad)
local notation "B" => (H).obj ((U₀) ⋙ (right))
local notation "K" => (H).obj ((D) ⋙ (tw))
local notation "v" => (H).mapIso (universalTensorCoordinates (k := k) r s unit two)
local notation "z" => (freeSections (Λ₀) (Spec (.of A)) ⋙ presheafToSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} (Λ₀))).map (KummerSign.deck s (et₂))
local notation "aOp" x:arg => Functor.whiskerRight (τ x) (right)
local notation "qOp" => Functor.whiskerLeft (U₀) ((curriedTensor (ModSheaf (Spec (.of A)) (Λ₀))).flip.map (z))
local notation "coord" g:arg => Functor.whiskerLeft (T) (coordinateTensorDeck r s unit two (Λ₀) g)
local notation "wgt" g:arg => stacksSignedValue ι ψ g
local notation "pair" x:arg b:arg => (phaseDeckCoordinates k).symm (x,b)

private theorem universalDeck_pair (x : k) (b : Bool) :
    (H).map (coord (pair x b)) = (H).map (aOp x) ≫ (if b then (H).map (qOp) else 𝟙 (B)) := by
  have co := coordinateTensorDeck_coordinates r s unit two (Λ₀) x b
  cases b
  · rw [ite_eq_right (by decide : ¬ false = true),Category.comp_id]
    apply (H).congr_map
    rw [co]
    exact NatTrans.ext (funext fun _ ↦ tensorHom_id _ _)
  · rw [ite_eq_left rfl,← (H).map_comp]
    apply (H).congr_map
    rw [co]
    exact NatTrans.ext (funext fun _ ↦ tensorHom_def _ _)

variable (odd : ringChar k ≠ 2)
local notation "pr" => universalCharacterTowerRetract (k := k) r odd
local notation "sr" => jointPermutationRetract r s (et₂) odd (H)
local notation "act" g:arg => (H).map (universalJointDeck r s unit two g)

/-- Equality of endomorphisms, before taking traces or multiplicities. -/
theorem universalJointDeck_average :
    (Fintype.card (PhaseDeck k) : Coeff)⁻¹ • (∑ g : PhaseDeck k, (wgt g) • (act g)) = (sr).r ≫ (sr).i := by
  let a : B ⟶ B := ∑ x : k, twoAdicLift ι ψ x • (H).map (aOp x)
  let c : B ⟶ B := (H).map (qOp)
  let p : K ⟶ K := (H).map (Functor.whiskerRight ((pr).r ≫ (pr).i) (tw))
  let t : K ⟶ K := (H).map ((KummerSign.tensorDiagram (D)).map (z))
  let q : Coeff := Fintype.card k
  have card : (Fintype.card (PhaseDeck k) : Coeff) = q*2 := by
    rw [Fintype.card_congr (phaseDeckCoordinates k),Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  let A (x : k) : Module.End Coeff B := ((H).map (aOp x)).hom
  have form : (∑ g : PhaseDeck k, (wgt g) • (H).map (coord g)) = a ≫ (𝟙 (B)-c) := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_sum,ModuleCat.hom_smul,ModuleCat.hom_comp,ModuleCat.hom_id,ModuleCat.hom_sub]
    rw [← (phaseDeckCoordinates k).symm.sum_comp]
    simp only [a,ModuleCat.hom_sum,ModuleCat.hom_smul]
    apply Eq.trans _ (splitPairSum (twoAdicLift ι ψ) A c.hom)
    apply Finset.sum_congr rfl
    rintro ⟨x,b⟩ _
    have weight : (wgt (pair x b)) = (if b then -1 else 1)*twoAdicLift ι ψ x := by
      rw [stacksSignedValue,Equiv.apply_symm_apply]
    rw [weight]
    apply congrArg
    have eq := congrArg ModuleCat.Hom.hom (universalDeck_pair (Ω := Ω) r s unit two f J d ι ψ x b)
    cases b <;> exact eq
  have add : a ≫ (v).hom = (v).hom ≫ (q • p) := universalTensorCoordinates_additive (Ω := Ω) r s unit two f J d ι ψ odd
  have sign : c ≫ (v).hom = (v).hom ≫ t := universalTensorCoordinates_second (Ω := Ω) r s unit two f J d ι ψ (z)
  have normalized := doubledProjector (v).hom a c p t q (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) add sign
  apply (cancel_epi (v).hom).mp
  have commute (g : PhaseDeck k) : (H).map (coord g) ≫ (v).hom = (v).hom ≫ (act g) := by
    change _ ≫ (H).map _ = (H).map _ ≫ (H).map (_ ≫ _ ≫ _)
    rw [← (H).map_comp,← (H).map_comp,Iso.hom_inv_id_assoc]
  have all : (∑ g : PhaseDeck k, (wgt g) • (H).map (coord g)) ≫ (v).hom =
      (v).hom ≫ (∑ g : PhaseDeck k, (wgt g) • (act g)) := by
    simp only [Preadditive.sum_comp,Preadditive.comp_sum,Linear.smul_comp,Linear.comp_smul,commute]
  rw [card,Linear.comp_smul,← all,← Linear.smul_comp,form,jointPermutationRetract_factors]
  exact normalized

end DimensionGrowth.Deligne
