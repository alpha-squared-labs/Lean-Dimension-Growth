/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.FiniteField
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzProjectivePencil
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleSpecializationCone

/-! Katz, Theorem 13, in the coordinates of the project's specialization
signature. Both ranks and the matrix are taken from the same rational
higher direct image of the proper pencil. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped Polynomial
open DimensionGrowth.EtaleSpecialization DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.Katz.ProjectivePencil

variable {k : Type} [Field k] {n r : ℕ}

/-- The fixed quadric and cubic and the moving hyperplane v − T z₀
used in the third clause of the KATZ node. -/
def quadricCubic (q f : Poly k (n+1)) (v : Vec k n) (hq : q.IsHomogeneous 2)
    (hf : f.IsHomogeneous 3) : ProjectivePencil k n 2 where
  equations := ![q,f]
  homogeneous j := by fin_cases j <;> first | exact ⟨2,hq⟩ | exact ⟨3,hf⟩
  H := rename (Fin.castAdd 1) (linForm v)
  D := X (Fin.last n)
  degree := 1
  homH := IsHomogeneous.rename_isHomogeneous (IsHomogeneous.sum _ _ 1
    fun j _ ↦ isHomogeneous_C_mul_X (v j) j)
  homD := isHomogeneous_X _ _

variable (F : ProjectivePencil k n r)
  {Φ Ψ : (Spec (.of k[X])).smallEtaleTopology.Point} (u : Ψ ⟶ Φ)
local notation "D" i:arg => directImageTower 2 F.projection i
local notation "V" P:arg i:arg => rationalStalk 2 (D i) P

/-- Coordinates on the actual geometric stalks, whenever they are finite dimensional. -/
def stalkSpecialization (i : ℕ) [FiniteDimensional ℚ_[2] (V Φ i)]
    [FiniteDimensional ℚ_[2] (V Ψ i)] : StalkSpecialization where
  specialRank := Module.finrank ℚ_[2] (V Φ i)
  genericRank := Module.finrank ℚ_[2] (V Ψ i)
  map := (Module.finBasis ℚ_[2] (V Ψ i)).equivFun.toLinearMap.comp
    ((rationalStalkMap 2 (D i) u).hom.comp (Module.finBasis ℚ_[2] (V Φ i)).equivFun.symm.toLinearMap)

theorem stalkSpecialization_surjective_iff (i : ℕ) [FiniteDimensional ℚ_[2] (V Φ i)]
    [FiniteDimensional ℚ_[2] (V Ψ i)] :
    Function.Surjective (F.stalkSpecialization u i).map ↔
      Function.Surjective (rationalStalkMap 2 (D i) u) := by
  let a := (Module.finBasis ℚ_[2] (V Φ i)).equivFun
  let b := (Module.finBasis ℚ_[2] (V Ψ i)).equivFun
  change Function.Surjective (b ∘ (rationalStalkMap 2 (D i) u) ∘ a.symm) ↔ _
  exact (EquivLike.comp_surjective _ b).trans (EquivLike.surjective_comp a.symm _)

theorem stalkSpecialization_bijective_iff (i : ℕ) [FiniteDimensional ℚ_[2] (V Φ i)]
    [FiniteDimensional ℚ_[2] (V Ψ i)] :
    Function.Bijective (F.stalkSpecialization u i).map ↔
      Function.Bijective (rationalStalkMap 2 (D i) u) := by
  let a := (Module.finBasis ℚ_[2] (V Φ i)).equivFun
  let b := (Module.finBasis ℚ_[2] (V Ψ i)).equivFun
  change Function.Bijective (b ∘ (rationalStalkMap 2 (D i) u) ∘ a.symm) ↔ _
  exact (EquivLike.comp_bijective _ b).trans (EquivLike.bijective_comp a.symm _)

theorem specialization_range [∀ i, FiniteDimensional ℚ_[2] (V Φ i)]
    [∀ i, FiniteDimensional ℚ_[2] (V Ψ i)] (b : ℕ)
    (finite : ∀ m, Finite (Φ.sheafFiber.obj ((D b).obj m) : ModuleCat.{0} ℤ_[2]))
    (vanish : ∀ (m : ℕᵒᵖ) (i : ℕ), b ≤ i → IsZero ((comparisonCone u
      (directImageComplex F.projection ((constantSheaf F.totalSpace.smallEtaleTopology _).obj
        ((coefficientTower 2).obj m)))).homology i)) :
    ∀ i, b ≤ i → Function.Surjective (F.stalkSpecialization u i).map ∧
      (b < i → Function.Bijective (F.stalkSpecialization u i).map) := by
  obtain ⟨crit,above⟩ := rational_directImage_range_of_cone_vanishing u F.projection 2 b finite vanish
  intro i hi
  rcases hi.eq_or_lt with rfl | lt
  · exact ⟨(F.stalkSpecialization_surjective_iff u b).mpr crit,fun h ↦ (lt_irrefl _ h).elim⟩
  · have bij := (ConcreteCategory.isIso_iff_bijective _).mp (above i lt)
    exact ⟨(F.stalkSpecialization_surjective_iff u i).mpr bij.2,
      fun _ ↦ (F.stalkSpecialization_bijective_iff u i).mpr bij⟩

end DimensionGrowth.Katz.ProjectivePencil
