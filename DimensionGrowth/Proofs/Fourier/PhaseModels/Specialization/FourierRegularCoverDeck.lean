/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPermutationCover
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteGSetCover

/-! The common connected cover attached to the trivial subgroup has its
faithful geometric right-translation action over the original marked line. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped IntermediateField
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (B : SubgroupPermutationCover D C ⊥)
local notation "K₀" => Alg k
local notation "F₀" => RatFunc (K₀)
local notation "G" => Gal(C.N/(F₀))
local notation "x₀" => curveGeometricGenericPoint (K₀) D.u
local notation "fib" => finiteEtaleFiberFunctor (x₀)
local notation "p₀" => curveGenericMonodromy (K₀) D.u
local notation "res" => (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := GenericPoint (K₀)) C.N)

namespace SubgroupPermutationCover

/-- Label the sheets of the common regular cover by the elements of its Galois group. -/
def regularSheets : (fib).obj B.cover ≃ (G) :=
  B.sheets.trans (QuotientGroup.quotientBot («G» := G)).toEquiv

local notation "e" => regularSheets D C B

theorem regularSheets_smul (g : GeometricGroup (K₀)) (t : (fib).obj B.cover) :
    (e) ((p₀) g • t) = (res) g * (e) t := by
  unfold regularSheets
  simp only [Equiv.trans_apply,B.equivariant]
  obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (B.sheets t)
  rw [←hz]
  rfl

private theorem exists_translation (g : G) :
    ∃ a : B.cover ⟶ B.cover, ∀ t, (e) ((fib).map a t) = (e) t * g⁻¹ := by
  let f (t : (fib).obj B.cover) := (e).symm ((e) t * g⁻¹)
  have eq (t) : (e) (f t) = (e) t * g⁻¹ := (e).apply_symm_apply _
  obtain ⟨a,ha⟩ := exists_hom_of_equivariant (x₀) f (by
    intro γ t
    obtain ⟨σ,rfl⟩ := curveGenericMonodromy_surjective (K₀) D.u γ
    apply (e).injective
    rw [eq,regularSheets_smul,regularSheets_smul,eq,mul_assoc])
  exact ⟨a,fun t ↦ (congrArg (e) (ha t)).trans (eq _)⟩

/-- The Galois group acts on the actual cover. On sheets this is right
multiplication by the inverse, commuting with the geometric fundamental group. -/
def regularOpenAction : (G) →* CategoryTheory.End B.cover where
  toFun g := .of (exists_translation D C B g).choose
  map_one' := by
    apply CategoryTheory.End.ext
    apply finiteEtaleFiberFunctor_map_injective (x₀)
    intro t
    apply (e).injective
    change (e) ((fib).map (exists_translation D C B 1).choose t) = (e) ((fib).map (𝟙 _) t)
    rw [(fib).map_id B.cover,ConcreteCategory.id_apply]
    simpa only [inv_one,mul_one] using (exists_translation D C B 1).choose_spec t
  map_mul' g h := by
    apply CategoryTheory.End.ext
    apply finiteEtaleFiberFunctor_map_injective (x₀)
    intro t
    apply (e).injective
    change (e) ((fib).map (exists_translation D C B (g*h)).choose t) =
      (e) ((fib).map ((exists_translation D C B h).choose ≫ (exists_translation D C B g).choose) t)
    rw [Functor.map_comp]
    change _ = (e) ((fib).map (exists_translation D C B g).choose ((fib).map (exists_translation D C B h).choose t))
    rw [(exists_translation D C B (g*h)).choose_spec,(exists_translation D C B g).choose_spec,
      (exists_translation D C B h).choose_spec,mul_inv_rev,mul_assoc]

theorem regularOpenAction_sheets (g : G) (t : (fib).obj B.cover) :
    (e) ((fib).map ((regularOpenAction D C B g).asHom) t) = (e) t * g⁻¹ :=
  (exists_translation D C B g).choose_spec t

theorem regularOpenAction_injective : Function.Injective (regularOpenAction D C B) := by
  intro g h eq
  have atOne := congrArg (fun a : CategoryTheory.End B.cover ↦ (e) ((fib).map a.asHom ((e).symm 1))) eq
  rw [regularOpenAction_sheets,regularOpenAction_sheets,(e).apply_symm_apply,one_mul,one_mul] at atOne
  exact inv_injective atOne

end SubgroupPermutationCover
end DimensionGrowth.Fourier
