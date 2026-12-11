/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveBinaryStalkBounds
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveFiniteTateTrace
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveBinaryStalkBounds

/-! Single-degree binary devissage for an arbitrary finite additive
coefficient group annihilated by a power of two. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}

private def abelianProduct {I : Type} [Fintype I] (F : Ab ⥤ Ab) [F.Additive] (A : I → Ab) :
    F.obj (AddCommGrpCat.of (∀ i, A i)) ≅ AddCommGrpCat.of (∀ i, F.obj (A i)) := by
  let : PreservesLimit (Discrete.functor A) F := preservesProduct_of_preservesBiproduct F
  exact F.mapIso (limit.isoLimitCone (AddCommGrpCat.HasLimit.productLimitCone A)).symm ≪≫
    PreservesProduct.iso F A ≪≫ limit.isoLimitCone (AddCommGrpCat.HasLimit.productLimitCone _)

/-- A functor with at most (2^n)^j values on each cyclic precision has at
most |A|^j values on every finite binary-primary coefficient group A. -/
theorem binaryModule_card (F : Ab ⥤ Ab) [F.Additive] (j : ℕ)
    (cyc : ∀ n : ℕ, Finite (F.obj (AddCommGrpCat.of (ZMod (2^n)))) ∧
      Nat.card (F.obj (AddCommGrpCat.of (ZMod (2^n)))) ≤ (2^n)^j)
    (A : Ab) [Finite A] (n : ℕ) (killed : ∀ x : A, (2^n) • x = 0) :
    Finite (F.obj A) ∧ Nat.card (F.obj A) ≤ (Nat.card A)^j := by
  classical
  obtain ⟨I,hI,t,pos,⟨w⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let e := w.trans (DirectSum.addEquivProd _)
  have divides (i : I) : t i ∣ 2^n := by
    let v : ∀ i, ZMod (t i) := Pi.single i 1
    have h := congrArg (fun x ↦ e x i) (killed (e.symm v))
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [v,Nat.smul_one_eq_cast] using h)
  let V (i : I) := AddCommGrpCat.of (ZMod (t i))
  have fac (i : I) : Finite (F.obj (V i)) ∧ Nat.card (F.obj (V i)) ≤ (t i)^j := by
    obtain ⟨d,_,hd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (divides i)
    exact (congrArg (fun a : ℕ ↦ Finite (F.obj (AddCommGrpCat.of (ZMod a))) ∧
      Nat.card (F.obj (AddCommGrpCat.of (ZMod a))) ≤ a^j) hd).mpr (cyc d)
  have (i : I) : Finite (F.obj (V i)) := (fac i).1
  let iso : A ≅ AddCommGrpCat.of (∀ i, V i) := e.toAddCommGrpIso
  let r := (F.mapIso iso ≪≫ abelianProduct F V).addCommGroupIsoToAddEquiv.toEquiv
  refine ⟨Finite.of_equiv _ r.symm,?_⟩
  rw [Nat.card_congr r,Nat.card_congr e.toEquiv,Nat.card_pi,Nat.card_pi,← Finset.prod_pow]
  exact Finset.prod_le_prod (fun i _ ↦ by simpa only [Nat.card_zmod] using (fac i).2)

variable {X Y : Scheme.{0}} (p : X ⟶ Y) {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
local notation "AbStalk" d:arg => constantSheaf X.smallEtaleTopology Ab ⋙ (abelianEtalePush p).rightDerived d ⋙
  (Scheme.pointSmallEtale s).sheafFiber (A := Ab)
local notation "Z" a:arg => AddCommGrpCat.of (ZMod (2^a))

/-- The bound needed for the actual surviving sheaf (j=1) or for any
vanishing degree (j=0) follows from the one mod-two stalk on the same base
and in the same degree, uniformly for all binary coefficients. -/
theorem projectiveBinaryStalk_finiteModule (d j : ℕ)
    (base : Finite ((AbStalk d).obj (Z 1)) ∧ Nat.card ((AbStalk d).obj (Z 1)) ≤ 2^j)
    (A : Ab) [Finite A] (n : ℕ) (killed : ∀ x : A, (2^n) • x = 0) :
    Finite ((AbStalk d).obj A) ∧ Nat.card ((AbStalk d).obj A) ≤ (Nat.card A)^j := by
  let Φ := (Scheme.pointSmallEtale s).sheafFiber (A := Ab)
  let R := (abelianEtalePush p).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let F := constantSheaf X.smallEtaleTopology Ab ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ R ⋙
    DerivedCategory.homologyFunctor _ (d : ℤ) ⋙ Φ
  let : Φ.Additive := (Scheme.pointSmallEtale s).sheafFiber.additive_of_preserves_binary_products
  let e (N : Ab) : F.obj N ≅ (AbStalk d).obj N :=
    Φ.mapIso (Deligne.boundedRightDerivedIso (abelianEtalePush p) ((constantSheaf _ Ab).obj N) d)
  apply (transferBound (e A) _).mp
  apply binaryModule_card F j _ A n killed
  intro a
  apply (transferBound (e (Z a)) _).mpr
  have b := projectiveBinaryStalk_bound p s d (2^j) base a
  refine ⟨b.1,b.2.trans_eq ?_⟩
  rw [← pow_mul,← pow_mul,Nat.mul_comm j a]

end DimensionGrowth.EndpointOrthogonality
