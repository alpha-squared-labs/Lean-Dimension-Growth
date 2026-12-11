/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomBaseChange
import TauCeti.Algebra.Category.ModuleCat.Tower.AdicSystem
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! Reducing the coefficient ring modulo an integer gives the actual
cokernel sheaf, without flatness of the original coefficient module. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Pointwise ChangeOfRings
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {R : Type} [CommRing R] (m : ℕ)
local notation "I" => Ideal.span ({(m:R)} : Set R)
local notation "Q" => R ⧸ (I)
local notation "q" => algebraMap R (Q)
local notation "D" => ModuleCat.restrictScalars.{0} (q)
local notation "res" => sheafCompose X.smallEtaleTopology (D)
local instance restrictTower (N : ModuleCat.{0} (Q)) : IsScalarTower R (Q) ↑((D).obj N) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- A sheaf map exhibiting extension of scalars along R → R/(m)
identifies its target over R with the cokernel of multiplication by m. -/
def cokernelOfCoefficientReduction {F : ModSheaf X R} {G : ModSheaf X (Q)}
    (v : F ⟶ (res).obj G) [IsIso (extendSheafMap (q) v)] :
    cokernel (m • 𝟙 F) ≅ (res).obj G := by
  let P := geometricStalks X R
  have (x : X) : (P x).Additive := (P x).additive_of_preserves_binary_products
  have multiple (x : X) (z : (P x).obj F) : (P x).map (m • 𝟙 F) z = m • z := by
    rw [Functor.map_nsmul,(P x).map_id]
    rfl
  have ker (x : X) (z : (P x).obj F) : (P x).map v z = 0 ↔ ∃ w, m • w = z := by
    let Φ := Scheme.pointSmallEtale (geometricPoint x)
    let c := (Φ.sheafFiberCompIso (D)).app G
    let w := semilinearStalkMap (q) v Φ
    have bc := (extendModuleMap_isIso_iff_baseChange w).mp (semilinearStalkMap_baseChange (q) v Φ)
    have hk := ((IsBaseChange.quotient_iff (I) w.hom).mp bc).2
    have test : (P x).map v z = 0 ↔ w z = 0 :=
      ⟨fun e ↦ by change c.hom ((P x).map v z) = 0; rw [e,map_zero],
       fun e ↦ c.toLinearEquiv.injective (e.trans (map_zero c.toLinearEquiv).symm)⟩
    rw [test,← LinearMap.mem_ker,hk,Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top,true_and,Nat.cast_smul_eq_nsmul]
    rfl
  have zero : (m • 𝟙 F) ≫ v = 0 := by
    apply geometricStalks_conservative.jointlyFaithful.map_injective
    intro x
    rw [Functor.map_comp,Functor.map_zero]
    exact ModuleCat.hom_ext (LinearMap.ext fun z ↦ (ker x _).mpr ⟨z,(multiple x z).symm⟩)
  let C := ShortComplex.mk (m • 𝟙 F) v zero
  have ex : C.Exact := (geometricStalks_conservative.exact_iff C).mpr fun x ↦
    ModuleCat.shortComplex_exact _ fun z ↦ by
      change (P x).map v z = 0 ↔ ∃ w, (P x).map (m • 𝟙 F) w = z
      simpa only [multiple] using ker x z
  have : Epi C.g := quotientSheafMap_epi (q) (Ideal.Quotient.mk_surjective) v
  exact (cokernelIsCokernel C.f).coconePointUniqueUpToIso ex.gIsCokernel

end DimensionGrowth.Katz
