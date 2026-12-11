/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.FiniteCoefficientQuotients
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-! Construction of the injection of the lowest precision into the
highest precision from the actual reductions. Descent through the
cokernel is global; the exactness tests take place in finite stalks. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.FiniteCoefficientQuotients

variable {A : Type} [CommRing A] {C : Type*} [Category* C] [Abelian C]
  {I : Type*} (P : I → C ⥤ ModuleCat.{0} A)
  [∀ t, (P t).Additive] [∀ t, PreservesFiniteLimits (P t)] [∀ t, PreservesFiniteColimits (P t)]

omit [∀ t, PreservesFiniteLimits (P t)] [∀ t, PreservesFiniteColimits (P t)] in
private theorem stalk_multiple (t : I) {M : C} (r : ℕ) (x : (P t).obj M) :
    (P t).map (r • 𝟙 M) x = r • x := by
  rw [Functor.map_nsmul,(P t).map_id]
  rfl

/-- For stalks free over the indicated cyclic coefficient rings, the
inclusion of the lowest level is the unique descent of multiplication by
`a` through reduction to modulus `b`. In particular the construction
does not require any section of either reduction. -/
theorem exists_shortExact_of_reductions (points : JointlyReflectIsomorphisms P)
    {F M N : C} (q : M ⟶ F) (r : M ⟶ N) (a b : ℕ) [NeZero a] [NeZero b] [NeZero (a*b)]
    (qsurj : ∀ t, Function.Surjective ((P t).map q))
    (rsurj : ∀ t, Function.Surjective ((P t).map r))
    (coordinates : ∀ t, ∃ (ι : Type) (_ : Finite ι),
      Nonempty ((P t).obj F ≃+ (ι → ZMod b)) ∧
      Nonempty ((P t).obj M ≃+ (ι → ZMod (a*b))) ∧
      Nonempty ((P t).obj N ≃+ (ι → ZMod a))) :
    ∃ (i : F ⟶ M) (h : i ≫ r = 0), q ≫ i = a • 𝟙 M ∧ (ShortComplex.mk i r h).ShortExact := by
  have kernels (t : I) (x : (P t).obj M) :
      (((P t).map q) x = 0 ↔ ∃ y, b • y = x) ∧
      (((P t).map r) x = 0 ↔ ∃ y, a • y = x) ∧
      (a • x = 0 ↔ ∃ y, b • y = x) := by
    obtain ⟨ι,fin,⟨lo⟩,⟨mid⟩,⟨hi⟩⟩ := coordinates t
    exact ⟨reduction_zero_iff (dvd_mul_left b a) ((P t).map q).hom.toAddMonoidHom (qsurj t) mid lo x,
      reduction_zero_iff (dvd_mul_right a b) ((P t).map r).hom.toAddMonoidHom (rsurj t) mid hi x,
      annihilator_of_coordinates a b mid x⟩
  have eqzero {Y Z : C} (f : Y ⟶ Z) (h : ∀ t (x : (P t).obj Y), (P t).map f x = 0) : f = 0 := by
    apply points.jointlyFaithful.map_injective
    intro t
    rw [Functor.map_zero]
    exact ModuleCat.hom_ext (LinearMap.ext (h t))
  have bq : (b • 𝟙 M) ≫ q = 0 := by
    apply eqzero
    intro t x
    rw [Functor.map_comp,ModuleCat.comp_apply,stalk_multiple]
    exact (kernels t _).1.mpr ⟨x,rfl⟩
  let S := ShortComplex.mk (b • 𝟙 M) q bq
  have hex : S.Exact := (points.exact_iff S).mpr fun t ↦
    ModuleCat.shortComplex_exact _ fun x ↦ by
      change (P t).map q x = 0 ↔ ∃ y, (P t).map (b • 𝟙 M) y = x
      simpa only [stalk_multiple] using (kernels t x).1
  have eqp : Epi q := (points.jointlyReflectEpimorphisms.epi_iff q).mpr
    fun t ↦ (ModuleCat.epi_iff_surjective _).mpr (qsurj t)
  have : Epi S.g := eqp
  have ba : S.f ≫ (a • 𝟙 M) = 0 := by
    apply eqzero
    intro t x
    change (P t).map ((b • 𝟙 M) ≫ (a • 𝟙 M)) x = 0
    rw [Functor.map_comp,ModuleCat.comp_apply,stalk_multiple,stalk_multiple]
    exact (kernels t _).2.2.mpr ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := hex.desc' (a • 𝟙 M) ba
  change q ≫ i = a • 𝟙 M at hi
  have value (t : I) (x : (P t).obj M) : (P t).map i ((P t).map q x) = a • x := by
    rw [← ModuleCat.comp_apply,← Functor.map_comp,hi,stalk_multiple]
  have ir : i ≫ r = 0 := by
    apply eqzero
    intro t x
    obtain ⟨y,rfl⟩ := qsurj t x
    rw [Functor.map_comp,ModuleCat.comp_apply,value]
    exact (kernels t _).2.1.mpr ⟨y,rfl⟩
  refine ⟨i,ir,hi,(points.shortExact_iff _).mpr fun t ↦ ?_⟩
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change (P t).map r x = 0 ↔ ∃ v, (P t).map i v = x
    rw [(kernels t x).2.1]
    exact ⟨fun ⟨y,h⟩ ↦ ⟨_, (value t y).trans h⟩, fun ⟨v,h⟩ ↦ by
      obtain ⟨y,rfl⟩ := qsurj t v
      exact ⟨y,(value t y).symm.trans h⟩⟩
  · apply (injective_iff_map_eq_zero ((P t).map i).hom.toAddMonoidHom).mpr
    intro v hv
    obtain ⟨y,rfl⟩ := qsurj t v
    exact (kernels t y).1.mpr ((kernels t y).2.2.mp ((value t y).symm.trans hv))
  · exact rsurj t

end DimensionGrowth.FiniteCoefficientQuotients
