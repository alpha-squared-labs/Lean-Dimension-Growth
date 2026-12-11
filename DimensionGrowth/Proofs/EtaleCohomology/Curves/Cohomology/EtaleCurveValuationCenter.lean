/-
The stalk compatibility calculation follows the Tau Ceti contributors,
AlgebraicGeometry/Scheme/Place/Proper, revision 76161b5b, copyright 2026,
licensed under Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicardOrder
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.Topology.KrullDimension.Basic
public import Mathlib.Topology.JacobsonSpace

/-! Centers of DVRs on proper integral curves, with comparison of the
ordinary normalized orders in their common function field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A local homomorphism from a valuation ring to a domain inducing the
identity on their common fraction field is an isomorphism. -/
theorem valuationRing_bijective_of_commonField {T R F : Type*} [CommRing T] [IsDomain T]
    [ValuationRing T] [CommRing R] [IsDomain R] [Field F] [Algebra T F] [IsFractionRing T F]
    [Algebra R F] [IsFractionRing R F] (g : T →+* R) [IsLocalHom g]
    (over : ∀ a, algebraMap R F (g a) = algebraMap T F a) : Function.Bijective g := by
  have iR := IsFractionRing.injective R F
  refine ⟨fun a b eq ↦ IsFractionRing.injective T F ((over a).symm.trans ((congrArg (algebraMap R F) eq).trans (over b))),?_⟩
  intro b
  by_cases hb : b = 0
  · exact ⟨0,(map_zero _).trans hb.symm⟩
  have hbF := (map_ne_zero_iff _ iR).mpr hb
  rcases ValuationRing.isInteger_or_isInteger T (algebraMap R F b) with ⟨a,he⟩ | ⟨a,he⟩
  · exact ⟨a,iR ((over a).trans he)⟩
  · have inv : g a * b = 1 := by
      apply iR
      rw [map_mul,over,he,inv_mul_cancel₀ hbF,map_one]
    obtain ⟨u,rfl⟩ := isUnit_of_map_unit g a (isUnit_iff_dvd_one.mpr ⟨b,inv.symm⟩)
    refine ⟨↑u⁻¹,?_⟩
    have h := congrArg (fun z ↦ g (↑u⁻¹) * z) inv
    simpa only [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul,mul_one] using h.symm

/-- An isomorphism of DVRs inside their common field preserves the order
of every field unit. -/
theorem dvrOrder_eq_of_commonFieldEquiv {T R F : Type*} [CommRing T] [IsDomain T]
    [IsDiscreteValuationRing T] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra T F] [IsFractionRing T F] [Algebra R F] [IsFractionRing R F]
    (e : T ≃+* R) (over : ∀ z, algebraMap R F (e z) = algebraMap T F z) (a : Additive Fˣ) :
    cartierLocalOrder T F a = cartierLocalOrder R F a := by
  let : Algebra T R := e.toRingHom.toAlgebra
  exact (cartierLocalOrder_map T F (S := R) (L := F) (RingHom.id _)
    (fun z ↦ (over z).symm) (IsLocalRing.map_ringEquiv_maximalIdeal e) a).symm

variable {X Y : Scheme.{0}} [IsIntegral X] (R : Type) [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Algebra R X.functionField] [IsFractionRing R X.functionField]
local notation "η" => X.fromSpecStalk (genericPoint X)
local notation "inc" => Spec.map (CommRingCat.ofHom (algebraMap R X.functionField))
local notation "s₀" => IsLocalRing.closedPoint R
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R X.functionField] in
/-- The valuative square over an affine base is specified by commutation
of the two scalar maps to the function field. -/
theorem curveValuationSquare_of_scalarMap {k : Type} [CommRing k] (f : X ⟶ Spec (.of k))
    (a : k →+* R) (over : (algebraMap R X.functionField).comp a = (Spec.preimage ((η) ≫ f)).hom) :
    CommSq (η) (inc) f (Spec.map (CommRingCat.ofHom a)) := by
  constructor
  rw [← Spec.map_comp,← Spec.map_preimage ((η) ≫ f)]
  exact congrArg Spec.map (CommRingCat.hom_ext over.symm)

variable (f : X ⟶ Y) (base : Spec (.of R) ⟶ Y) (square : CommSq (X.fromSpecStalk (genericPoint X))
  (Spec.map (CommRingCat.ofHom (algebraMap R X.functionField))) f base)

include square in
/-- The proper valuative criterion gives a unique extension of the function-field point. -/
theorem properCurve_uniqueValuationLift [IsProper f] :
    ∃! l : Spec (.of R) ⟶ X, (inc) ≫ l = (η) ∧ l ≫ f = base := by
  let S : ValuativeCommSq f :=
    { R := R, K := X.functionField, i₁ := (η), i₂ := base, commSq := square }
  have criterion := (IsProper.eq_valuativeCriterion.le _ _ f (inferInstanceAs (IsProper f))).1.1.1 S
  let u := criterion.some
  obtain ⟨l,h₁,h₂⟩ := u.default
  refine ⟨l,⟨h₁,h₂⟩,?_⟩
  rintro t ⟨ht₁,ht₂⟩
  have eq : (⟨t,ht₁,ht₂⟩ : S.commSq.LiftStruct) = ⟨l,h₁,h₂⟩ := (u.uniq _).trans (u.uniq _).symm
  exact congrArg CommSq.LiftStruct.l eq

variable (l : Spec (.of R) ⟶ X) (fac : Spec.map (CommRingCat.ofHom (algebraMap R X.functionField)) ≫ l = X.fromSpecStalk (genericPoint X))
local notation "center" => l (s₀)
local notation "st" => X.presheaf.stalk (center)
include fac

omit [IsFractionRing R X.functionField] in
/-- The local map at the center commutes with both embeddings in the function field. -/
theorem valuationLift_stalk_over (a : st) :
    algebraMap R X.functionField (Scheme.stalkClosedPointTo l a) = algebraMap st X.functionField a := by
  have hg : Spec.map (CommRingCat.ofHom (algebraMap st X.functionField)) ≫ X.fromSpecStalk (center) = (η) :=
    X.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)
  have hspec : Spec.map (Scheme.stalkClosedPointTo l ≫ CommRingCat.ofHom (algebraMap R X.functionField)) =
      Spec.map (CommRingCat.ofHom (algebraMap st X.functionField)) := by
    rw [← cancel_mono (X.fromSpecStalk (center)),Spec.map_comp,Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk,fac,hg]
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) a

/-- A nontrivial discrete valuation has a nongeneric center. -/
theorem valuationLift_center_nongeneric : center ≠ genericPoint X := by
  intro eq
  apply IsDiscreteValuationRing.not_isField R
  apply (IsFractionRing.surjective_iff_isField (R := R) (K := X.functionField)).mp
  have h : Function.Surjective (algebraMap st X.functionField) := by
    apply IsFractionRing.surjective_iff_isField.mpr
    rw [eq]
    exact Field.toIsField X.functionField
  intro b
  obtain ⟨a,rfl⟩ := h b
  exact ⟨Scheme.stalkClosedPointTo l a,valuationLift_stalk_over R l fac a⟩

/-- The ordinary local ring of a valuation center on a regular curve equals
the given DVR as a ring in the common function field. -/
def valuationLift_stalkEquiv [ValuationRing st] : st ≃+* R :=
  RingEquiv.ofBijective (Scheme.stalkClosedPointTo l).hom
    (valuationRing_bijective_of_commonField (Scheme.stalkClosedPointTo l).hom (valuationLift_stalk_over R l fac))

/-- The usual normalized order of each rational function at its center is
the normalized order computed directly in the given DVR. -/
theorem valuationLift_stalkOrder [IsDiscreteValuationRing st] (a : Additive X.functionFieldˣ) :
    cartierLocalOrder st X.functionField a = cartierLocalOrder R X.functionField a := by
  exact dvrOrder_eq_of_commonFieldEquiv (valuationLift_stalkEquiv R l fac) (valuationLift_stalk_over R l fac) a

/-- On a one-dimensional integral scheme the center of a function-field DVR is closed. -/
theorem valuationLift_center_closed (dim : topologicalKrullDim X = 1) : IsClosed {center} := by
  have bound (z : X) : Order.coheight z ≤ 1 := by exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim z).trans_eq dim
  apply TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one bound
  apply le_antisymm (bound _)
  rw [Order.one_le_iff_pos,Order.coheight_pos]
  intro h
  apply valuationLift_center_nongeneric R l fac
  exact (Specializes.antisymm (h (genericPoint_specializes (center))) (genericPoint_specializes (center))).eq

/-- On a separated scheme a compatible embedding of the ordinary local ring
forces the specified point to equal the center of the lift. -/
theorem valuationLift_eq_of_compatibleStalk [X.IsSeparated] (x : X) (e : X.presheaf.stalk x →+* R)
    [IsLocalHom e] (over : ∀ a, algebraMap R X.functionField (e a) = algebraMap (X.presheaf.stalk x) X.functionField a) :
    x = center := by
  let g : Spec (.of R) ⟶ X := Spec.map (CommRingCat.ofHom e) ≫ X.fromSpecStalk x
  have over' : CommRingCat.ofHom e ≫ CommRingCat.ofHom (algebraMap R X.functionField) =
      CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext over
  have dom : IsDominant (inc) := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    change RingHom.ker (algebraMap R X.functionField) ≤ nilradical R
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R X.functionField)]
    exact bot_le
  have eq : g = l := by
    apply ext_of_isDominant (inc)
    rw [fac]
    change (inc) ≫ Spec.map (CommRingCat.ofHom e) ≫ X.fromSpecStalk x = _
    rw [← Category.assoc,← Spec.map_comp,over']
    exact X.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)
  have image : g (s₀) = x := by
    change X.fromSpecStalk x (Spec.map (CommRingCat.ofHom e) (s₀)) = x
    rw [Spec_closedPoint,Scheme.fromSpecStalk_closedPoint]
  exact image.symm.trans (congrArg (fun h : Spec (.of R) ⟶ X ↦ h (s₀)) eq)

omit fac in
/-- On a proper curve with valuation local rings at its closed points, a
function-field DVR has exactly one closed center with the same embedded ring. -/
theorem properCurve_uniqueDVRCenter [IsProper f] [X.IsSeparated] (dim : topologicalKrullDim X = 1)
    (regular : ∀ x : X, IsClosed {x} → ValuationRing (X.presheaf.stalk x))
    (sq : CommSq (η) (inc) f base) :
    ∃! x : closedPoints X, ∃ e : X.presheaf.stalk x.val ≃+* R,
      ∀ a, algebraMap R X.functionField (e a) = algebraMap (X.presheaf.stalk x.val) X.functionField a := by
  obtain ⟨t,⟨ht,_⟩,_⟩ := properCurve_uniqueValuationLift R f base sq
  let x : closedPoints X := ⟨t (s₀),valuationLift_center_closed R t ht dim⟩
  have : ValuationRing (X.presheaf.stalk (t (s₀))) := regular x x.property
  let e := valuationLift_stalkEquiv R t ht
  refine ⟨x,⟨e,valuationLift_stalk_over R t ht⟩,?_⟩
  rintro y ⟨v,hv⟩
  have : IsLocalHom v.toRingHom := isLocalHom_of_leftInverse v.symm.toRingHom v.left_inv
  exact Subtype.ext (valuationLift_eq_of_compatibleStalk R t ht y v.toRingHom hv)

end DimensionGrowth.EtaleCompactSections
