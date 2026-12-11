/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneOpenClosedCut
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.DeligneFrobeniusExactSpectra

/-! Multiplicities and power traces on the summands of the project's actual
constructible selector. The splitting is a biproduct of coefficient functors
and is equivariant for any natural cohomological Frobenius. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v

section Splitting
variable {C : Type*} [Category* C] [Preadditive C]
    {K : Type} [Field K] (G : C ⥤ ModuleCat.{v} K) [G.Additive] (φ : G ⟶ G)

def realizesMappedRoots (ι : K →+* ℂ) (X : C) (s : Multiset ℂ) : Prop :=
  ∃ _ : Module.Finite K (G.obj X), ((φ.app X).hom.charpoly.map ι).roots = s

theorem realizesMappedRoots_biprod (ι : K →+* ℂ) {M X Y : C} [HasBinaryBiproduct X Y] (e : M ≅ X ⊞ Y) {s t : Multiset ℂ}
    (l : realizesMappedRoots G φ ι X s) (r : realizesMappedRoots G φ ι Y t) : realizesMappedRoots G φ ι M (s+t) := by
  obtain ⟨fx,rfl⟩ := l
  obtain ⟨fy,rfl⟩ := r
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryProducts _
  let b := G.mapIso e ≪≫ G.mapBiprod X Y
  let p := ModuleCat.biprodIsoProd (G.obj X) (G.obj Y)
  let a := (b ≪≫ p).toLinearEquiv
  let fm : Module.Finite K (G.obj M) := Module.Finite.equiv a.symm
  refine ⟨fm,?_⟩
  have fst : p.hom ≫ ModuleCat.ofHom (LinearMap.fst K (G.obj X) (G.obj Y)) = biprod.fst := by
    rw [←ModuleCat.biprodIsoProd_inv_comp_fst]
    exact p.hom_inv_id_assoc _
  have snd : p.hom ≫ ModuleCat.ofHom (LinearMap.snd K (G.obj X) (G.obj Y)) = biprod.snd := by
    rw [←ModuleCat.biprodIsoProd_inv_comp_snd]
    exact p.hom_inv_id_assoc _
  have first : φ.app M ≫ b.hom ≫ biprod.fst = b.hom ≫ biprod.fst ≫ φ.app X := by
    simpa only [b,Iso.trans_hom,Functor.mapIso_hom,Functor.mapBiprod_hom,Category.assoc,biprod.lift_fst,
      biprod.lift_fst_assoc,←Functor.map_comp_assoc,←Functor.map_comp] using (φ.naturality (e.hom ≫ biprod.fst)).symm
  have second : φ.app M ≫ b.hom ≫ biprod.snd = b.hom ≫ biprod.snd ≫ φ.app Y := by
    simpa only [b,Iso.trans_hom,Functor.mapIso_hom,Functor.mapBiprod_hom,Category.assoc,biprod.lift_snd,
      biprod.lift_snd_assoc,←Functor.map_comp_assoc,←Functor.map_comp] using (φ.naturality (e.hom ≫ biprod.snd)).symm
  have action (x : G.obj M) : a ((φ.app M) x) = ((φ.app X) (a x).1,(φ.app Y) (a x).2) := by
    apply Prod.ext
    · rw [←fst] at first
      exact ConcreteCategory.congr_hom first x
    · rw [←snd] at second
      exact ConcreteCategory.congr_hom second x
  have conj : a.conj (φ.app M).hom = (φ.app X).hom.prodMap (φ.app Y).hom := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := a.surjective x
    exact (congrArg (fun z ↦ a ((φ.app M) z)) (a.symm_apply_apply x)).trans (action x)
  rw [← a.charpoly_conj (φ.app M).hom,conj,LinearMap.charpoly_prodMap,Polynomial.map_mul,
    Polynomial.roots_mul (mul_ne_zero ((LinearMap.charpoly_monic _).map ι).ne_zero ((LinearMap.charpoly_monic _).map ι).ne_zero)]

def realizesRoots {C : Type*} [Category* C] (G : C ⥤ ModuleCat.{v} ℂ) (φ : G ⟶ G) (X : C) (s : Multiset ℂ) : Prop :=
  ∃ _ : Module.Finite ℂ (G.obj X), (φ.app X).hom.charpoly.roots = s

theorem realizesRoots_biprod {C : Type*} [Category* C] [Preadditive C] (G : C ⥤ ModuleCat.{v} ℂ)
    [G.Additive] (φ : G ⟶ G) {M X Y : C} [HasBinaryBiproduct X Y] (e : M ≅ X ⊞ Y) {s t : Multiset ℂ}
    (l : realizesRoots G φ X s) (r : realizesRoots G φ Y t) : realizesRoots G φ M (s+t) := by
  simpa only [realizesMappedRoots,realizesRoots,Polynomial.map_id] using
    realizesMappedRoots_biprod G φ (RingHom.id ℂ) e (by simpa only [realizesMappedRoots,realizesRoots,Polynomial.map_id] using l)
      (by simpa only [realizesMappedRoots,realizesRoots,Polynomial.map_id] using r)

end Splitting

namespace OpenClosedCut
variable {X : Scheme.{0}} (R : Type) [CommRing R]
local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat.{0} R)
local notation "part" O:arg => etaleModuleOpenRestriction (Scheme.Opens.ι O) R ⋙ extensionByZero (Scheme.Opens.ι O) R
local notation "edge" O:arg => constructibleBoundaryFunctor (R:=R) O

def selectBranchBiprod (O : X.Opens) (A B E : Sh ⥤ Sh) [E.Additive] :
    (constructibleOpenFunctor O A B ⋙ E) ≅ ((A ⋙ (part O)) ⋙ E) ⊞ ((B ⋙ (edge O)) ⋙ E) :=
  let a := biprod.uniqueUpToIso (A ⋙ (part O)) (B ⋙ (edge O)) (pointwiseBinaryBicone.isBilimit _ _)
  let H := (Functor.whiskeringRight Sh Sh Sh).obj E
  let _ : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBinaryProducts _
  H.mapIso a ≪≫ H.mapBiprod _ _

/-- Each retained or discarded leaf carries the composite of the actual
open and boundary functors along its path, in their original order. -/
def leafSum (T : OpenClosedCut X) (l r : (Sh ⥤ Sh) → Multiset ℂ) (E : Sh ⥤ Sh) : Multiset ℂ :=
  match T with
  | .retain => l E
  | .discard => r E
  | .branch O a b => a.leafSum l r ((part O) ⋙ E) + b.leafSum l r ((edge O) ⋙ E)

def allLeaves (T : OpenClosedCut X) (l r : (Sh ⥤ Sh) → Prop) (E : Sh ⥤ Sh) : Prop :=
  match T with
  | .retain => l E
  | .discard => r E
  | .branch O a b => a.allLeaves l r ((part O) ⋙ E) ∧ b.allLeaves l r ((edge O) ⋙ E)

theorem realizesRoots_select (T : OpenClosedCut X) (A B E : Sh ⥤ Sh) [E.Additive]
    (G : (Sh ⥤ Sh) ⥤ ModuleCat.{v} ℂ) [G.Additive] (φ : G ⟶ G) (l r : (Sh ⥤ Sh) → Multiset ℂ)
    (leaves : T.allLeaves R (fun J ↦ realizesRoots G φ (A ⋙ J) (l J))
      (fun J ↦ realizesRoots G φ (B ⋙ J) (r J)) E) :
    realizesRoots G φ (T.select R A B ⋙ E) (T.leafSum R l r E) := by
  induction T generalizing E with
  | retain | discard => exact leaves
  | branch O a b ha hb =>
    have : (etaleModuleOpenRestriction O.ι R).Additive := (etaleModuleOpenRestriction O.ι R).additive_of_preserves_binary_products
    have : (extensionByZero O.ι R).IsLeftAdjoint := (extensionByZeroAdjunction O.ι).isLeftAdjoint
    have : PreservesBinaryBiproducts (extensionByZero O.ι R) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
    have : (extensionByZero O.ι R).Additive := Functor.additive_of_preservesBinaryBiproducts _
    exact realizesRoots_biprod G φ (selectBranchBiprod R O (a.select R A B) (b.select R A B) E)
      (ha _ leaves.1) (hb _ leaves.2)

theorem leafSum_forall (T : OpenClosedCut X) (l r : (Sh ⥤ Sh) → Multiset ℂ) (E : Sh ⥤ Sh) (P : ℂ → Prop)
    (valid : T.allLeaves R (fun J ↦ ∀ α ∈ l J, P α) (fun J ↦ ∀ α ∈ r J, P α) E) :
    ∀ α ∈ T.leafSum R l r E, P α := by
  induction T generalizing E with
  | retain | discard => exact valid
  | branch O a b ha hb =>
    intro α mem
    rcases Multiset.mem_add.mp mem with h|h
    · exact ha _ valid.1 α h
    · exact hb _ valid.2 α h

def leafValue (T : OpenClosedCut X) (l r : (Sh ⥤ Sh) → ℂ) (E : Sh ⥤ Sh) : ℂ :=
  match T with
  | .retain => l E
  | .discard => r E
  | .branch O a b => a.leafValue l r ((part O) ⋙ E) + b.leafValue l r ((edge O) ⋙ E)

theorem leafSum_powers (T : OpenClosedCut X) (l r : (Sh ⥤ Sh) → Multiset ℂ) (E : Sh ⥤ Sh) (e : ℕ) :
    ((T.leafSum R l r E).map (·^e)).sum =
      T.leafValue R (fun J ↦ ((l J).map (·^e)).sum) (fun J ↦ ((r J).map (·^e)).sum) E := by
  induction T generalizing E with
  | retain | discard => rfl
  | branch O a b ha hb => simp only [leafSum,leafValue,Multiset.map_add,Multiset.sum_add,ha,hb]

theorem leafValue_alternating (T : OpenClosedCut X) (l r : ℕ → (Sh ⥤ Sh) → ℂ) (E : Sh ⥤ Sh) (N : ℕ) :
    (∑ i ∈ Finset.range N, (-1 : ℂ)^i * T.leafValue R (l i) (r i) E) =
      T.leafValue R (fun J ↦ ∑ i ∈ Finset.range N, (-1 : ℂ)^i * l i J)
        (fun J ↦ ∑ i ∈ Finset.range N, (-1 : ℂ)^i * r i J) E := by
  induction T generalizing E with
  | retain | discard => rfl
  | branch O a b ha hb => simp only [leafValue,mul_add,Finset.sum_add_distrib,ha,hb]

end OpenClosedCut
end DimensionGrowth.Deligne
