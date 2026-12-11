/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldStalkInvariants
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Module.Torsion.Free

/-! The local calculation in Weil II, §1.8. At the closed geometric point
of a strictly henselian trait the stalk of the generic direct image is the
invariant submodule for the absolute Galois group of the fraction field. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleBaseChange DimensionGrowth.EtaleField DimensionGrowth.EtaleCompactSections
open DimensionGrowth.EtaleSpecialization DimensionGrowth.AffineEtaleStalk

open scoped TensorProduct nonZeroDivisors

namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (A : CommRingCat.{0}) [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
  (K : Type) [Field K] (j : Spec (.of K) ⟶ Spec A) {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "P" => Scheme.pointSmallEtale (HenselianPoint.localClosedPoint A)
local notation "G" => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K))))

/-- The closed stalk is identified with invariants by taking sections on
the strict local scheme and then the germ over the separable closure. -/
def strictLocalDirectImageInvariants (F : Sheaf (Spec (.of K)).smallEtaleTopology M) :
    ((P).sheafFiber.obj ((push j R).obj F) : M) ≃ₗ[R] fieldStalkInvariants K F :=
  ((pointPushSections j (P) (strictLocalSections A)).app F).toLinearEquiv.trans
    (fieldSectionsInvariants K F)

/-- The local comparison with the geometric generic stalk is natural in
the sheaf, so it can be applied before taking the coefficient inverse limit. -/
def strictLocalDirectImageGerm : (push j R) ⋙ (P).sheafFiber ⟶ (G).sheafFiber := by
  let sections := ((sheafSections (Spec (.of K)).smallEtaleTopology M).obj (op (baseObject _)))
  let germ : sections ⟶ (G).sheafFiber :=
    { app F := fieldGlobalGerm K F
      naturality _ _ f := ((G).toPresheafFiber_naturality f.hom _ (fieldBasePoint K)).symm }
  exact (pointPushSections j (P) (strictLocalSections A)).hom ≫ germ

theorem strictLocalDirectImageGerm_apply (F : Sheaf (Spec (.of K)).smallEtaleTopology M) (a) :
    (strictLocalDirectImageGerm A K j).app F a = (strictLocalDirectImageInvariants A K j F a).val := rfl

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (D : ℕᵒᵖ ⥤ Sheaf (Spec (.of K)).smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))

/-- Integral comparison from the inverse limit of the actual direct-image
stalks to the inverse limit of the geometric generic stalks. -/
def strictLocalAdicGerm :
    adicStalk ℓ (D ⋙ push j ℤ_[ℓ]) (P) ⟶ adicStalk ℓ D (G) :=
  lim.map (Functor.whiskerLeft D (strictLocalDirectImageGerm A K j))

private theorem adicGerm_projection (n : ℕᵒᵖ) (a) :
    limit.π (D ⋙ (G).sheafFiber) n (strictLocalAdicGerm A K j ℓ D a) =
    (strictLocalDirectImageInvariants A K j (D.obj n)
      (limit.π ((D ⋙ push j ℤ_[ℓ]) ⋙ (P).sheafFiber) n a)).val := by
  exact ConcreteCategory.congr_hom (limMap_π (Functor.whiskerLeft D (strictLocalDirectImageGerm A K j)) n) a

/-- Every integral vector fixed by inertia comes from a unique point of
the closed stalk tower. The transitions need not be surjective. -/
theorem strictLocalAdicGerm_fixed_iff (a : adicStalk ℓ D (G)) :
    (∀ σ : Gal(SeparableClosure K/K), adicStalkMap ℓ D (pointMap (RingHom.id K) σ) a = a) ↔
      ∃! x, strictLocalAdicGerm A K j ℓ D x = a := by
  let S := (D ⋙ push j ℤ_[ℓ]) ⋙ (P).sheafFiber
  let T := D ⋙ (G).sheafFiber
  let cmp := strictLocalDirectImageGerm A K j (R := ℤ_[ℓ])
  let e (n : ℕᵒᵖ) := strictLocalDirectImageInvariants A K j (D.obj n)
  have inj (n) : Function.Injective (cmp.app (D.obj n)) :=
    Subtype.val_injective.comp (e n).injective
  have fixed (σ : Gal(SeparableClosure K/K)) (n : ℕᵒᵖ) (a : adicStalk ℓ D (G)) :
      limit.π T n (adicStalkMap ℓ D (pointMap (RingHom.id K) σ) a) =
        (pointMap (RingHom.id K) σ).sheafFiber.app (D.obj n) (limit.π T n a) :=
    ConcreteCategory.congr_hom (adicStalkMap_projection ℓ D (pointMap (RingHom.id K) σ) n) a
  constructor
  · intro ha
    let v (n) : fieldStalkInvariants K (D.obj n) := ⟨limit.π T n a, fun σ ↦
      (fixed σ n a).symm.trans (congrArg (limit.π T n) (ha σ))⟩
    let s : (S ⋙ forget _).sections := ⟨fun n ↦ (e n).symm (v n), by
      intro m n f
      apply inj n
      change (S.map f ≫ cmp.app (D.obj n)) ((e m).symm (v m)) = _
      rw [show S.map f ≫ cmp.app (D.obj n) = cmp.app (D.obj m) ≫ T.map f from cmp.naturality (D.map f)]
      change T.map f ((e m) ((e m).symm (v m))).val = ((e n) ((e n).symm (v n))).val
      simp only [LinearEquiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom (limit.w T f) a⟩
    let l := isLimitOfPreserves (forget (ModuleCat ℤ_[ℓ])) (limit.isLimit S)
    let x := (Types.isLimitEquivSections l).symm s
    have hx (n) : limit.π S n x = (e n).symm (v n) := Types.isLimitEquivSections_symm_apply l s n
    refine ⟨x, Concrete.limit_ext T _ _ (fun n ↦ ?_), fun x' h ↦ Concrete.limit_ext S _ _ (fun n ↦ ?_)⟩
    · rw [adicGerm_projection]
      change ((e n) (limit.π S n x)).val = _
      rw [hx, LinearEquiv.apply_symm_apply]
    · apply inj n
      change ((e n) (limit.π S n x')).val = ((e n) (limit.π S n x)).val
      rw [hx, LinearEquiv.apply_symm_apply]
      exact (adicGerm_projection A K j ℓ D n x').symm.trans (congrArg (limit.π T n) h)
  · rintro ⟨x,rfl,_⟩ σ
    apply Concrete.limit_ext T
    intro n
    rw [fixed, adicGerm_projection]
    exact (e n (limit.π S n x)).property σ

/-- After extending a module to the fraction field of the ground ring, every
vector can be written as a nonzero scalar times one integral vector. -/
private theorem exists_smul_latticeVector {R E V : Type*} [CommRing R] [IsDomain R] [Field E]
    [Algebra R E] [IsFractionRing R E] [AddCommGroup V] [Module R V] (y : E ⊗[R] V) :
    ∃ (c : Eˣ) (v : V), y = (c : E) • (1 ⊗ₜ[R] v) := by
  let i := TensorProduct.mk R E V 1
  obtain ⟨⟨v,s⟩, h⟩ := IsLocalizedModule.surj R⁰ i y
  let a := algebraMap R E s.val
  have nz : a ≠ 0 := (IsFractionRing.to_map_eq_zero_iff (K := E)).not.mpr (nonZeroDivisors.ne_zero s.property)
  let u := Units.mk0 a nz
  refine ⟨u⁻¹,v,?_⟩
  change s.val • y = 1 ⊗ₜ[R] v at h
  rw [← IsScalarTower.algebraMap_smul E s.val y] at h
  change (u : E) • y = 1 ⊗ₜ[R] v at h
  rw [←h,smul_smul,Units.inv_mul,one_smul]

/-- Inverting the nonzero scalars commutes with the simultaneous fixed
submodule of any family of lattice endomorphisms. The generic lattice
is torsion-free, and the group of operators may be infinite. -/
theorem fractionFixed_iff_unique_lift {R : Type*} [CommRing R] [IsDomain R] (E : Type*)
    [Field E] [Algebra R E] [IsFractionRing R E]
    {W V : Type*} [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V]
    [Module.IsTorsionFree R V] {I : Type*} (g : I → Module.End R V) (f : W →ₗ[R] V)
    (inj : Function.Injective f)
    (desc : ∀ v, (∀ i, g i v = v) ↔ ∃ w, f w = v) (y : E ⊗[R] V) :
    (∀ i, (g i).baseChange E y = y) ↔ ∃! x, f.baseChange E x = y := by
  let l := TensorProduct.mk R E V 1
  have linj : Function.Injective l := (IsLocalizedModule.injective_iff_isRegular R⁰ l).mpr
    fun s ↦ (IsRegular.of_ne_zero (nonZeroDivisors.ne_zero s.property)).isSMulRegular
  have : Module.Flat R E := IsLocalization.flat E R⁰
  have finj : Function.Injective (f.baseChange E) := Module.Flat.lTensor_preserves_injective_linearMap f inj
  constructor
  · intro hy
    obtain ⟨c,v,rfl⟩ := exists_smul_latticeVector y
    have fixed (i) : g i v = v := by
      apply linj
      have h := hy i
      rw [map_smul, LinearMap.baseChange_tmul] at h
      exact c.isUnit.smul_left_cancel.mp h
    obtain ⟨w,hw⟩ := (desc v).mp fixed
    refine ⟨(c : E) • (1 ⊗ₜ[R] w), ?_, fun z hz ↦ finj ?_⟩
    · simp only [map_smul, LinearMap.baseChange_tmul, hw]
    · simpa only [map_smul, LinearMap.baseChange_tmul, hw] using hz
  · rintro ⟨x,rfl,_⟩ i
    obtain ⟨c,w,rfl⟩ := exists_smul_latticeVector x
    simp only [map_smul, LinearMap.baseChange_tmul, (desc (f w)).mpr ⟨w,rfl⟩ i]

/-- In a torsion-free generic lattice, passing to the rational stalk of
the levelwise direct image identifies exactly the vectors fixed by local
inertia, for the actual rational action on the generic stalk. -/
theorem strictLocalRationalGerm_fixed_iff [Module.IsTorsionFree ℤ_[ℓ] (adicStalk ℓ D (G))]
    (y : rationalStalk ℓ D (G)) :
    (∀ σ : Gal(SeparableClosure K/K), rationalStalkMap ℓ D (pointMap (RingHom.id K) σ) y = y) ↔
      ∃! x : rationalStalk ℓ (D ⋙ push j ℤ_[ℓ]) (P),
        (ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map (strictLocalAdicGerm A K j ℓ D) x = y := by
  let f := (strictLocalAdicGerm A K j ℓ D).hom
  let g (σ : Gal(SeparableClosure K/K)) := (adicStalkMap ℓ D (pointMap (RingHom.id K) σ)).hom
  have fixed (w) := strictLocalAdicGerm_fixed_iff A K j ℓ D w
  have inj : Function.Injective f := by
    intro v w h
    apply Concrete.limit_ext ((D ⋙ push j ℤ_[ℓ]) ⋙ (P).sheafFiber)
    intro n
    apply (strictLocalDirectImageInvariants A K j (D.obj n)).injective
    apply Subtype.ext
    exact (adicGerm_projection A K j ℓ D n v).symm.trans
      ((congrArg (limit.π (D ⋙ (G).sheafFiber) n) h).trans (adicGerm_projection A K j ℓ D n w))
  have desc (v) : (∀ σ, g σ v = v) ↔ ∃ w, f w = v :=
    ⟨fun h ↦ ((fixed v).mp h).exists, fun ⟨w,h⟩ ↦ (fixed v).mpr ⟨w,h,fun _ h' ↦ inj (h'.trans h.symm)⟩⟩
  exact fractionFixed_iff_unique_lift ℚ_[ℓ] g f inj desc y

end DimensionGrowth.Deligne
