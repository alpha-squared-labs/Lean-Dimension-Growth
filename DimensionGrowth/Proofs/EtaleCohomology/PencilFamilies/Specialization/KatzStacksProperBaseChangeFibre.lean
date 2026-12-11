/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzAdicTraitFibre
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilSpecializationComparison
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacks095TTransfer
import all DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre

/-! Tag 095T applied to the actual specialization maps at finite and rational precision. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections EtaleSpecialization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Y) {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
/-- The geometric-fibre comparison is the stalk of the base change map followed by the
identification of the higher direct image over a separably closed field with cohomology. -/
theorem stalkToFibre_isIso_of_higher (F : Sheaf X.smallEtaleTopology M) (q : ℕ)
    (h : IsIso (higher f s (pullback.fst f s) (pullback.snd f s) pullback.condition F q)) :
    IsIso (stalkToFibre f F s q) := by
  change IsIso ((higherNat f s (pullback.fst f s) (pullback.snd f s) pullback.condition q).app F) at h
  unfold stalkToFibre stalkToFibreNat
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp]
  infer_instance

/-- The Tag 095T hypothesis on one morphism gives the canonical geometric-stalk comparison
at all geometric points, degrees and coefficients annihilated by a positive integer. -/
theorem stalkToFibre_isIso_of_stacks095T (hf : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} f)
    (F : Sheaf X.smallEtaleTopology M) (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 F = 0) (q : ℕ) :
    IsIso (stalkToFibre f F s q) :=
  stalkToFibre_isIso_of_higher f s F q (higher_isIso_of_stacks095T_of_annihilator f s _ _
    (IsPullback.of_hasPullback f s) hf F N pos ann q)

/-- The very same proper base-change input gives the rational-stalk comparison of the Katz
coefficient tower, including degree zero, after taking its actual reduction maps. -/
theorem rationalStalkToFibre_isIso_of_stacks095T (hf : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} f)
    (ℓ : ℕ) [Fact ℓ.Prime] (q : ℕ) :
    IsIso (rationalStalkToFibre f s ℓ q) := by
  apply rationalStalkToFibre_isIso
  intro n
  let S := constantSheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ])
  let t : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  have : S.Additive := (constantSheafAdj _ _ t).left_adjoint_additive
  exact stalkToFibre_isIso_of_stacks095T f s hf _ (ℓ ^ (n.unop + 1))
    (pow_pos (Fact.out : ℓ.Prime).pos _) (coefficientAnnihilator_map S (coefficientTower_annihilator ℓ n.unop)) q

end DimensionGrowth.EtaleBaseChange

namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleBaseChange EtaleCompactSections EtaleSpecialization EtaleNearbyCycles
attribute [local instance] HasDerivedCategory.standard traitHenselian traitResidueClosed
set_option quotPrecheck false
variable {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CommRing R]
  {Y : Scheme.{0}} (π : Y ⟶ Spec (.of (_root_.Polynomial k))) (t : Ω)
local notation "M" => ModuleCat.{0} R
local notation "Tmap" => trait (k := k) t
local notation "j" => pullback.snd (traitGenericParameter (Ω := Ω)).hom (pullback.snd π (Tmap))
local notation "b" => traitSpecialMember π t
local notation "pb" g:arg => arithmeticPullback g M

/-- For the completed pencil, Tag 095T supplies both the closed and the geometric generic
fibre comparisons in the transfer of the nearby-cycle specialization range. -/
theorem specializationAt_range_of_stacks095T
    (hf : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} π)
    (F : Sheaf Y.smallEtaleTopology M) (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 F = 0) (q : ℕ)
    (properRestriction : Function.Bijective (hypercohomologyRestriction (b) (q : ℤ)
      (directImageComplex (j) ((pb (j)).obj ((pb (pullback.fst π (Tmap))).obj F))))) :
    let s := (specializationAt (k := k) t).sheafFiber.app (((push π R).rightDerived q).obj F)
    let g := globalSpecialization (j) (b) ((pb (pullback.fst π (Tmap))).obj F) q
    (Function.Surjective s ↔ Function.Surjective g) ∧ (Function.Bijective s ↔ Function.Bijective g) :=
  specializationAt_range_iff π t F q (stalkToFibre_isIso_of_stacks095T π _ hf F N pos ann q)
    (stalkToFibre_isIso_of_stacks095T π _ hf F N pos ann q) properRestriction

end DimensionGrowth.Katz.ProjectivePencil
