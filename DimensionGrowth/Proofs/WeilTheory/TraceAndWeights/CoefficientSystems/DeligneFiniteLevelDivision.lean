/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricFirstReduction
import Mathlib.CategoryTheory.CofilteredSystem

/-! Division on inverse limits of finite compact cohomology groups. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- A class in a tower of finite modules is divisible by m in the inverse limit
if each projection is divisible by m. The division fibres form a finite inverse system. -/
theorem finiteTower_divide_of_levelwise {R : Type} [CommRing R]
    (D : ℕᵒᵖ ⥤ ModuleCat.{0} R) [∀ i, Finite (D.obj i)] (m : ℕ) (x : ↑(limit D))
    (div : ∀ i, ∃ y : D.obj i, m • y = limit.π D i x) : ∃ y : ↑(limit D), m • y = x := by
  let T : ℕᵒᵖ ⥤ Type := {
    obj i := {y : D.obj i // m • y = limit.π D i x}
    map := fun {i j} f ↦ ↾fun y ↦ ⟨D.map f y.val, by
      rw [← map_nsmul, y.property]
      exact ConcreteCategory.congr_hom (limit.w D f) x⟩
    map_id := fun i ↦ by ext y; exact ConcreteCategory.congr_hom (D.map_id i) y.val
    map_comp := fun f g ↦ by ext y; exact ConcreteCategory.congr_hom (D.map_comp f g) y.val }
  have : ∀ i, Finite (T.obj i) := fun i ↦ inferInstanceAs (Finite {y : D.obj i // _})
  have : ∀ i, Nonempty (T.obj i) := fun i ↦ ⟨⟨(div i).choose, (div i).choose_spec⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system T
  let y : (D ⋙ forget _).sections := ⟨fun i ↦ (s i).val, fun f ↦ congrArg Subtype.val (hs f)⟩
  let c := isLimitOfPreserves (forget (ModuleCat R)) (limit.isLimit D)
  refine ⟨(Types.isLimitEquivSections c).symm y, Concrete.limit_ext D _ _ fun i ↦ ?_⟩
  rw [map_nsmul]
  exact (congrArg (m • ·) (Types.isLimitEquivSections_symm_apply c y i)).trans (s i).property

/-- Coefficient inclusions with image the reduction kernel and composite equal to
multiplication by m give division in the kernel on the finite inverse system. -/
theorem finiteTower_divide_of_exact_reductions {R : Type} [CommRing R] (m : ℕ)
    (D : ℕᵒᵖ ⥤ ModuleCat.{0} R) [∀ i, Finite (D.obj i)]
    (incl : ∀ n : ℕ, D.obj (op n) ⟶ D.obj (op (n+1)))
    (comp : ∀ n, incl n ≫ D.map (homOfLE n.le_succ).op = m • 𝟙 _)
    (ker : ∀ n (a : D.obj (op (n+1))), D.map (homOfLE (Nat.zero_le (n+1))).op a = 0 →
      ∃ y, incl n y = a)
    (x : ↑(limit D)) (hx : limit.π D (op 0) x = 0) : ∃ y : ↑(limit D), m • y = x := by
  apply finiteTower_divide_of_levelwise D m x
  intro i
  let n := i.unop
  let r := (homOfLE (Nat.zero_le (n+1))).op
  let t := (homOfLE n.le_succ).op
  let a := limit.π D (op (n+1)) x
  obtain ⟨y, hy⟩ := ker n a ((ConcreteCategory.congr_hom (limit.w D r) x).trans hx)
  refine ⟨y, (ConcreteCategory.congr_hom (comp n) y).symm.trans ?_⟩
  exact (congrArg (D.map t) hy).trans (ConcreteCategory.congr_hom (limit.w D t) x)

variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (ℓ : ℕ) [Fact ℓ.Prime]
    (S : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ])) (d : ℕ)
local notation "D" => smallGeometricCompactDiagram Ω f j ℓ d S
local notation "H" => extensionByZero j.immersion ℤ_[ℓ] ⋙ realizedLinearFunctor ℤ_[ℓ]
  (arithmeticPullback (fieldBaseChangeProj (Over.mk j.toBase) Ω) AddCommGrpCat.{0} ⋙
    Sheaf.functorH.{0,0} (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology d)

/-- In every degree, short exact coefficient reductions and finite residue cohomology
make each integral class in the first reduction kernel divisible by ℓ. -/
theorem geometricCompactIntegral_divide_of_finite_residue (red : HasFirstCoefficientReductions ℓ S)
    [Finite ((D).obj (op 0))] (x : ↑(limit (D))) (hx : limit.π (D) (op 0) x = 0) :
    ∃ y : ↑(limit (D)), ℓ • y = x := by
  have : ∀ i, Finite ((D).obj i) := fun i ↦ geometricCompactLevels_finite_of_modEll Ω f j ℓ S d red i.unop
  unfold HasFirstCoefficientReductions at red
  choose incl ur ru z ses using red
  let E := extensionByZero j.immersion ℤ_[ℓ]
  have : E.Additive := (extensionByZeroAdjunction j.immersion).left_adjoint_additive
  apply finiteTower_divide_of_exact_reductions ℓ (D) (fun n ↦ (H).map (incl n)) _ _ x hx
  · intro n
    exact (Functor.map_comp (H) _ _).symm.trans (((H).congr_map (ru n)).trans (by simp))
  · intro n a ha
    have h := arithmeticPullback_shortExact (fieldBaseChangeProj (Over.mk j.toBase) Ω) _
      (EtaleLinearHom.shortExact_underlyingAbelian _ (smallExtensionByZero_shortExact j.immersion ℤ_[ℓ] _ (ses n)))
    exact ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂' h d) a).mp ha

end DimensionGrowth.Deligne
