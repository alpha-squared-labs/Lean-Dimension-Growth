/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticOrderLimit

/-! A finite basis detects scalar extension across an additive functor
on coefficient modules, including functors with large output modules. -/
@[expose] public noncomputable section
open CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v w
variable {R S I : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype I]
    (b : Module.Basis I R S)
local notation "ρ" => algebraMap R S
local notation "B" M:arg => (ModuleCat.restrictScalars (ρ)).obj ((ModuleCat.extendScalars (ρ)).obj M)

def restrictedCoordinates (M : ModuleCat.{v} R) : (B M) ≃ₗ[R] (I → M) := by
  let e := finiteExtensionCoordinates b M
  refine { e.toEquiv with map_add' := e.map_add, map_smul' := ?_ }
  intro c x
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    funext i
    change b.equivFun (algebraMap R S c * (show S from s)) i • m = c • (b.equivFun (show S from s) i • m)
    rw [← Algebra.smul_def,map_smul,Pi.smul_apply,smul_assoc]
  | add x y hx hy =>
    change e (c • (x+y) : B M) = c • e (x+y)
    rw [smul_add,e.map_add,e.map_add,smul_add]
    exact congrArg₂ (· + ·) hx hy

def coordinateProjection (M : ModuleCat.{v} R) (i : I) : B M ⟶ M :=
  ModuleCat.ofHom (X := B M) (Y := M) ((LinearMap.proj i).comp (restrictedCoordinates b M).toLinearMap)

def basisColumn (M : ModuleCat.{v} R) (i : I) : M ⟶ B M :=
  (ModuleCat.extendRestrictScalarsAdj (ρ)).unit.app M ≫
    (ModuleCat.restrictScalars (ρ)).map (b i • 𝟙 ((ModuleCat.extendScalars (ρ)).obj M))

omit [Fintype I] in
private theorem basisColumn_apply (M : ModuleCat.{v} R) (i : I) (x : M) :
    basisColumn b M i x = b i ⊗ₜ[R,ρ] x := by
  change b i • ((1 : S) ⊗ₜ[R,ρ] x : (ModuleCat.extendScalars (ρ)).obj M) = _
  rw [ModuleCat.ExtendScalars.smul_tmul,mul_one]

private theorem basisColumn_coordinate [DecidableEq I] (M : ModuleCat.{v} R) (i j : I) :
    basisColumn b M i ≫ coordinateProjection b M j = if i = j then 𝟙 M else 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change coordinateProjection b M j (basisColumn b M i x) = _
  rw [basisColumn_apply]
  change b.equivFun (b i) j • x = _
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

private theorem coordinates_total (M : ModuleCat.{v} R) :
    ∑ i, coordinateProjection b M i ≫ basisColumn b M i = 𝟙 (B M) := by
  classical
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (restrictedCoordinates b M).injective
  funext j
  change coordinateProjection b M j ((∑ i, coordinateProjection b M i ≫ basisColumn b M i : B M ⟶ B M) x) =
    coordinateProjection b M j x
  simp only [ModuleCat.hom_sum,LinearMap.sum_apply,map_sum]
  rw [Finset.sum_eq_single j]
  · exact ConcreteCategory.congr_hom ((basisColumn_coordinate b M j j).trans (ite_eq_left rfl)) _
  · intro i _ h
    exact ConcreteCategory.congr_hom ((basisColumn_coordinate b M i j).trans (ite_eq_right h)) _
  · simp

variable (G : ModuleCat.{v} R ⥤ ModuleCat.{w} R) [G.Additive] (M : ModuleCat.{v} R)

/-- An additive group-valued realization of the restricted scalar extension
has one independent copy of the original module for each basis vector. -/
@[no_expose] def additiveExtensionCoordinates : G.obj (B M) ≃ₗ[R] (I → G.obj M) := by
  classical
  let p (i : I) := G.map (coordinateProjection b M i)
  let c (i : I) := G.map (basisColumn b M i)
  refine LinearEquiv.ofLinearMap (LinearMap.pi fun i ↦ (p i).hom)
    (∑ i, (c i).hom.comp (LinearMap.proj i)) ?_ ?_
  · apply LinearMap.ext
    intro y
    funext j
    simp only [LinearMap.comp_apply,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.proj_apply,LinearMap.id_apply]
    change p j (∑ i, c i (y i)) = y j
    rw [map_sum,Finset.sum_eq_single j]
    · have h := (G.map_comp (basisColumn b M j) (coordinateProjection b M j)).symm
      rw [basisColumn_coordinate,ite_eq_left rfl,G.map_id] at h
      exact ConcreteCategory.congr_hom h (y j)
    · intro i _ h
      have sq := (G.map_comp (basisColumn b M i) (coordinateProjection b M j)).symm
      rw [basisColumn_coordinate,ite_eq_right h,G.map_zero] at sq
      exact ConcreteCategory.congr_hom sq (y i)
    · simp
  · apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.proj_apply,LinearMap.id_apply]
    have eq := G.congr_map (coordinates_total b M)
    rw [G.map_sum,G.map_id] at eq
    simpa only [Functor.map_comp,ModuleCat.hom_sum,LinearMap.sum_apply,ModuleCat.comp_apply,ModuleCat.id_apply]
      using ConcreteCategory.congr_hom eq x

/-- It suffices to identify a scalar comparison on the columns of a finite
basis. The conclusion concerns the full extended modules. -/
theorem finiteExtension_isIso_of_columns {N : ModuleCat.{w} S}
    (e : (ModuleCat.restrictScalars (ρ)).obj N ≅ G.obj (B M))
    (t : (ModuleCat.extendScalars (ρ)).obj (G.obj M) ⟶ N)
    (col : ∀ i (x : G.obj M), e.hom (t (b i ⊗ₜ[R,ρ] x)) = G.map (basisColumn b M i) x) : IsIso t := by
  classical
  let h := additiveExtensionCoordinates b G M
  let coord := restrictedCoordinates b (G.obj M)
  let iso := e.toLinearEquiv.trans h
  have eq : ∀ x : B (G.obj M), iso (t x) = coord x := by
    intro x
    have decomp := ConcreteCategory.congr_hom (coordinates_total b (G.obj M)) x
    simp only [ModuleCat.hom_sum,LinearMap.sum_apply,ModuleCat.comp_apply,ModuleCat.id_apply] at decomp
    rw [← decomp]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    let y := coordinateProjection b (G.obj M) i x
    change h (e.hom (t (basisColumn b (G.obj M) i y))) = coord (basisColumn b (G.obj M) i y)
    rw [basisColumn_apply,col]
    funext j
    change G.map (coordinateProjection b M j) (G.map (basisColumn b M i) y) =
      (coordinateProjection b (G.obj M) j) (b i ⊗ₜ[R,ρ] y)
    have u := (G.map_comp (basisColumn b M i) (coordinateProjection b M j)).symm
    rw [basisColumn_coordinate] at u
    have v := ConcreteCategory.congr_hom (basisColumn_coordinate b (G.obj M) i j) y
    change coordinateProjection b (G.obj M) j (basisColumn b (G.obj M) i y) = _ at v
    rw [basisColumn_apply b (G.obj M) i y] at v
    by_cases hij : i = j
    · rw [ite_eq_left hij,G.map_id] at u
      exact (ConcreteCategory.congr_hom u y).trans (v.trans (congrArg (fun f : G.obj M ⟶ G.obj M ↦ f y) (ite_eq_left hij))).symm
    · rw [ite_eq_right hij,G.map_zero] at u
      exact (ConcreteCategory.congr_hom u y).trans (v.trans (congrArg (fun f : G.obj M ⟶ G.obj M ↦ f y) (ite_eq_right hij))).symm
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨fun x y hxy ↦ coord.injective ((eq x).symm.trans ((congrArg iso (hxy)).trans (eq y))),?_⟩
  intro y
  obtain ⟨x,hx⟩ := coord.surjective (iso y)
  exact ⟨x,iso.injective ((eq x).trans hx)⟩

end DimensionGrowth.Deligne
