/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.GeometricGroupPointDivision
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.PowerMapCotangent
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Tactic.Ring

/-! The square map on a separated integral algebraic group in characteristic
different from two. For an augmented square-zero algebra `B`, the two maps
from `Spec B` to `Spec (B ×ₖ B)` are jointly schematically dense. Comparing
the group law on these two maps shows that squaring acts by two on the
cotangent space at the identity. Krull intersection gives injectivity on
that local ring and hence dominance. For a commutative algebraic group over
an algebraically closed field, the rational-point image is then the whole
group by Chevalley's theorem and translation. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open Limits
universe u
namespace DimensionGrowth.GeometricGroup

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
variable (ε : B →ₐ[k] k)

/-- The two copies of a square-zero thickening joined along their common base. -/
private abbrev pairAlg := AlgHom.equalizer (ε.comp (AlgHom.fst k B B)) (ε.comp (AlgHom.snd k B B))
private abbrev splitAug := (Algebra.ofId k B).comp ε

private def pairMap (f g : B →ₐ[k] B) (h : ∀ x, ε (f x) = ε (g x)) :
    B →ₐ[k] pairAlg ε := (f.prod g).codRestrict _ h

/-- Add the two infinitesimal parts while keeping the common scalar. -/
private def pairAdd (sq : ∀ x y, ε x = 0 → ε y = 0 → x * y = 0) : pairAlg ε →ₐ[k] B where
  toFun z := z.val.1 + z.val.2 - splitAug ε z.val.1
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by
    change (x.val.1 + y.val.1) + (x.val.2 + y.val.2) - splitAug ε (x.val.1 + y.val.1) = _
    rw [map_add]
    ring
  map_mul' x y := by
    change (x.val.1 * y.val.1) + (x.val.2 * y.val.2) - splitAug ε (x.val.1 * y.val.1) = _
    rw [map_mul]
    have hx : ε x.val.1 = ε x.val.2 := x.property
    have hy : ε y.val.1 = ε y.val.2 := y.property
    have hxy := sq (x.val.1 - splitAug ε x.val.1) (y.val.2 - splitAug ε y.val.1)
      (by simp [splitAug]) (by simp [splitAug, hy])
    have hyx := sq (y.val.1 - splitAug ε y.val.1) (x.val.2 - splitAug ε x.val.1)
      (by simp [splitAug]) (by simp [splitAug, hx])
    linear_combination -hxy - hyx
  commutes' r := by
    change algebraMap k B r + algebraMap k B r - splitAug ε (algebraMap k B r) = _
    simp

private abbrev algObject (C : Type u) [CommRing C] [Algebra k C] :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k C)))

private abbrev ringArrow {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    (f : A →ₐ[k] C) : algObject (k := k) C ⟶ algObject A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = Spec.map (CommRingCat.ofHom (algebraMap k C))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext f.commutes))

private lemma ringArrow_comp {A C D : Type u} [CommRing A] [CommRing C] [CommRing D]
    [Algebra k A] [Algebra k C] [Algebra k D] (f : A →ₐ[k] C) (g : C →ₐ[k] D) :
    ringArrow g ≫ ringArrow f = ringArrow (g.comp f) :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)).symm

private lemma ringArrow_id {A : Type u} [CommRing A] [Algebra k A] :
    ringArrow (AlgHom.id k A) = 𝟙 _ :=
  Over.OverMorphism.ext (Spec.map_id (CommRingCat.of A))

set_option backward.isDefEq.respectTransparency false in
private lemma pair_hom_ext {G : Over (Spec (CommRingCat.of k))} [IsSeparated G.hom]
    {r s : algObject (pairAlg ε) ⟶ G}
    (r₁ : ringArrow ((AlgHom.fst k B B).comp (pairAlg ε).val) ≫ r =
      ringArrow ((AlgHom.fst k B B).comp (pairAlg ε).val) ≫ s)
    (r₂ : ringArrow ((AlgHom.snd k B B).comp (pairAlg ε).val) ≫ r =
      ringArrow ((AlgHom.snd k B B).comp (pairAlg ε).val) ≫ s) : r = s := by
  let inclusion := Spec.map (CommRingCat.ofHom (pairAlg ε).val.toRingHom)
  have : IsSchemeTheoreticallyDominant inclusion :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr Subtype.val_injective
  apply Over.OverMorphism.ext
  apply TauCeti.ext_of_isSchemeTheoreticallyDominant inclusion G.hom ((Over.w r).trans (Over.w s).symm)
  apply (cancel_epi (coprodSpec B B)).mp
  apply coprod.hom_ext
  · simp only [← Category.assoc, coprodSpec_inl, inclusion]
    rw [← Spec.map_comp]
    exact congrArg Over.Hom.left r₁
  · simp only [← Category.assoc, coprodSpec_inr, inclusion]
    rw [← Spec.map_comp]
    exact congrArg Over.Hom.left r₂

/-- Doubling a first-order point which reduces to the identity scales its
infinitesimal displacement by two, for any separated group scheme. -/
private theorem double_infinitesimal {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsSeparated G.hom]
    (sq : ∀ x y, ε x = 0 → ε y = 0 → x * y = 0) (p : algObject B ⟶ G)
    (h₀ : ringArrow ε ≫ p = 1) :
    let d := pairMap ε (AlgHom.id k B) (AlgHom.id k B) (fun _ ↦ rfl)
    ringArrow ((pairAdd ε sq).comp d) ≫ p = p ^ 2 := by
  let d := pairMap ε (AlgHom.id k B) (AlgHom.id k B) (fun _ ↦ rfl)
  let l := pairMap ε (AlgHom.id k B) (splitAug ε) (by intro x; simp [splitAug])
  let r := pairMap ε (splitAug ε) (AlgHom.id k B) (by intro x; simp [splitAug])
  have aug : ringArrow (splitAug ε) ≫ p = 1 := by
    rw [splitAug, ← ringArrow_comp, Category.assoc, h₀, MonObj.comp_one]
  have glue : ringArrow d ≫ p = (ringArrow l ≫ p) * (ringArrow r ≫ p) := by
    apply pair_hom_ext ε
    · simp only [MonObj.comp_mul, ← Category.assoc, ringArrow_comp]
      change ringArrow (AlgHom.id k B) ≫ p =
        (ringArrow (AlgHom.id k B) ≫ p) * (ringArrow (splitAug ε) ≫ p)
      rw [aug, _root_.mul_one]
    · simp only [MonObj.comp_mul, ← Category.assoc, ringArrow_comp]
      change ringArrow (AlgHom.id k B) ≫ p =
        (ringArrow (splitAug ε) ≫ p) * (ringArrow (AlgHom.id k B) ≫ p)
      rw [aug, _root_.one_mul]
  have hl : (pairAdd ε sq).comp l = AlgHom.id k B := by
    ext x
    change x + splitAug ε x - splitAug ε x = x
    exact add_sub_cancel_right ..
  have hr : (pairAdd ε sq).comp r = AlgHom.id k B := by
    ext x
    change splitAug ε x + x - splitAug ε (splitAug ε x) = x
    simp [splitAug]
  change ringArrow ((pairAdd ε sq).comp d) ≫ p = _
  rw [← ringArrow_comp, Category.assoc, glue, MonObj.comp_mul,
    ← Category.assoc, ← Category.assoc, ringArrow_comp, ringArrow_comp, hl, hr, ringArrow_id,
    Category.id_comp, pow_two]

private lemma ringArrow_injective {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] [Algebra k C] :
    Function.Injective (ringArrow (k := k) (A := A) (C := C)) := by
  intro f g eq
  have e : Spec.map (CommRingCat.ofHom f.toRingHom) = Spec.map (CommRingCat.ofHom g.toRingHom) :=
    congrArg Over.Hom.left eq
  apply AlgHom.ext
  intro a
  exact congrArg (fun (h : CommRingCat.of A ⟶ CommRingCat.of C) ↦ h a) (Spec.map_inj.mp e)

/-- The induced map on the local coordinate ring is injective by Krull intersection. -/
private theorem coordinate_doubling_injective {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra k A] [Nontrivial k] (unit : IsUnit (2 : A)) (aug : A →ₐ[k] k)
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsSeparated G.hom]
    (j : algObject A ⟶ G) [Mono j] (atOne : ringArrow aug ≫ j = 1)
    (f : A →ₐ[k] A) (dbl : ringArrow f ≫ j = j ^ 2) : Function.Injective f := by
  let I := RingHom.ker aug.toRingHom
  let B := A ⧸ I ^ 2
  let q : A →ₐ[k] B := Ideal.Quotient.mkₐ k _
  let ε : B →ₐ[k] k := Ideal.Quotient.liftₐ _ aug (fun _ h ↦ (Ideal.pow_le_self (by decide)) h)
  have comp : ε.comp q = aug := rfl
  have sq (x y : B) (hx : ε x = 0) (hy : ε y = 0) : x * y = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (I ^ 2) x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (I ^ 2) y
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I ^ 2)).mpr
    rw [pow_two]
    exact Ideal.mul_mem_mul (show x ∈ I from hx) (show y ∈ I from hy)
  let p := ringArrow q ≫ j
  have hp : ringArrow ε ≫ p = 1 := by rw [← Category.assoc, ringArrow_comp, comp, atOne]
  let d := pairMap ε (AlgHom.id k B) (AlgHom.id k B) (fun _ ↦ rfl)
  let δ := (pairAdd ε sq).comp d
  have p2 : ringArrow δ ≫ p = p ^ 2 := double_infinitesimal ε sq p hp
  have eq : q.comp f = δ.comp q := by
    apply ringArrow_injective
    apply (cancel_mono j).mp
    rw [← ringArrow_comp, ← ringArrow_comp, Category.assoc, dbl, MonObj.comp_pow, Category.assoc]
    exact p2.symm
  have augf : aug.comp f = aug := by
    apply ringArrow_injective
    apply (cancel_mono j).mp
    rw [← ringArrow_comp, Category.assoc, dbl, MonObj.comp_pow, atOne, one_pow]
  apply injective_of_scalar_on_cotangent I f.toRingHom 2 (RingHom.ker_ne_top _) _ unit
  · intro x hx
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I ^ 2)).mp
    change q (f x - 2 * x) = 0
    have h := DFunLike.congr_fun eq x
    change q (f x) = q x + q x - (algebraMap k B) (aug x) at h
    rw [show aug x = 0 from hx, map_zero, sub_zero] at h
    simp [h, two_mul]
  · intro a ha
    change aug a = 0
    rw [← DFunLike.congr_fun augf a]
    change aug (f a) = 0
    rw [show f a = 0 from ha, map_zero]

private lemma algFactor {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {G : Over (Spec (CommRingCat.of k))} (j : algObject A ⟶ G) (p : algObject B ⟶ G)
    (l : Spec (.of B) ⟶ Spec (.of A)) (hl : l ≫ j.left = p.left) :
    ∃ φ : A →ₐ[k] B, ringArrow φ ≫ j = p := by
  let t := Spec.preimage l
  have w : l ≫ (algObject (k := k) A).hom = (algObject (k := k) B).hom := by
    rw [← Over.w j, ← Category.assoc, hl, Over.w p]
  have comm : CommRingCat.ofHom (algebraMap k A) ≫ t = CommRingCat.ofHom (algebraMap k B) := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, Spec.map_preimage]
    exact w
  let φ : A →ₐ[k] B := { t.hom with
    commutes' := fun x ↦ congrArg (fun h : CommRingCat.of k ⟶ CommRingCat.of B ↦ h x) comm }
  refine ⟨φ, Over.OverMorphism.ext ?_⟩
  change Spec.map t ≫ j.left = p.left
  rwa [Spec.map_preimage]

private lemma lift_through_stalk {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R] (v : Spec R ⟶ X)
    (x : X) (h : v (IsLocalRing.closedPoint R) = x) :
    ∃ l : Spec R ⟶ Spec (X.presheaf.stalk x), l ≫ X.fromSpecStalk x = v := by
  subst x
  exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk v⟩

section Field
variable {K : Type u} [Field K] [NeZero (2 : K)]
set_option maxHeartbeats 500000 in
/-- Squaring is dominant on an integral locally Noetherian separated group
scheme over a field of characteristic different from two. -/
theorem square_dominant (G : Over (Spec (CommRingCat.of K))) [GrpObj G]
    [IsIntegral G.left] [IsLocallyNoetherian G.left] [IsSeparated G.hom] :
    IsDominant (Over.Hom.left ((𝟙 G) ^ 2)) := by
  let F : G ⟶ G := (𝟙 G) ^ 2
  let e : algObject (k := K) K ⟶ G := 1
  let x := e.left (IsLocalRing.closedPoint K)
  let A := G.left.presheaf.stalk x
  let b : CommRingCat.of K ⟶ A := Spec.preimage (G.left.fromSpecStalk x ≫ G.hom)
  let : Algebra K A := b.hom.toAlgebra
  let j : algObject A ⟶ G := Over.homMk (G.left.fromSpecStalk x) (by
    change _ = Spec.map b
    exact (Spec.map_preimage _).symm)
  have : Mono j := by
    apply (Over.forget (Spec (CommRingCat.of K))).mono_of_mono_map
    exact inferInstanceAs (Mono (G.left.fromSpecStalk x))
  obtain ⟨ε, hε⟩ := algFactor j e (Spec.map (Scheme.stalkClosedPointTo e.left))
    (Scheme.Spec_stalkClosedPointTo_fromSpecStalk e.left)
  have he : e ≫ F = e := by simp [F, MonObj.comp_pow, e]
  have hx : F.left x = x := congrArg (fun z : algObject K ⟶ G ↦ z.left (IsLocalRing.closedPoint K)) he
  obtain ⟨l, hl⟩ := lift_through_stalk (j ≫ F).left x (by
    change F.left ((G.left.fromSpecStalk x) (IsLocalRing.closedPoint A)) = x
    rw [Scheme.fromSpecStalk_closedPoint, hx])
  obtain ⟨f, hf⟩ := algFactor j (j ≫ F) l hl
  have dbl : ringArrow f ≫ j = j ^ 2 := by simpa [F, MonObj.comp_pow] using hf
  have unit : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))).map (algebraMap K A)
  have : IsDomain A := inferInstanceAs (IsDomain (G.left.presheaf.stalk x))
  have : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (G.left.presheaf.stalk x))
  have inj := coordinate_doubling_injective unit ε j hε f dbl
  have : IsDominant (ringArrow f).left := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f.toRingHom).mpr
    rw [(RingHom.injective_iff_ker_eq_bot f.toRingHom).mp inj]
    exact bot_le
  have : IsDominant j.left := by
    constructor
    change Dense (Set.range (G.left.fromSpecStalk x))
    rw [Scheme.range_fromSpecStalk, dense_iff_closure_eq, ← Set.univ_subset_iff,
      ← (genericPoint_spec G.left).def]
    exact closure_mono (Set.singleton_subset_iff.mpr ((genericPoint_spec G.left).specializes trivial))
  have : IsDominant (j.left ≫ F.left) := by
    change IsDominant (j ≫ F).left
    rw [← hf, Over.comp_left]
    infer_instance
  exact IsDominant.of_comp j.left F.left

/-- The square map on the field-valued points of any separated integral
commutative algebraic group of finite type is onto over an algebraically
closed field of characteristic different from two. -/
theorem square_points_surjective [IsAlgClosed K] (G : Over (Spec (CommRingCat.of K)))
    [GrpObj G] [IsCommMonObj G] [IsIntegral G.left] [IsSeparated G.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] :
    Function.Surjective (fun p : Points G ↦ p ^ 2) := by
  let F := powerMorphism G 2
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : QuasiSeparatedSpace G.left := quasiSeparatedSpace_of_quasiSeparated G.hom
  have : LocallyOfFiniteType (F.left ≫ G.hom) := by rw [Over.w F]; infer_instance
  have : LocallyOfFiniteType F.left := locallyOfFiniteType_of_comp F.left G.hom
  have : IsDominant F.left := square_dominant G
  exact power_points_surjective_of_dominant G 2
end Field
end DimensionGrowth.GeometricGroup
