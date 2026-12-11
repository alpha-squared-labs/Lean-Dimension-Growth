/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrames
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests
import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization
import Mathlib.Algebra.MvPolynomial.Monad

/-! Uniform coefficient tests for the two open conditions on a normal
quadratic system and polynomial coordinates for its cubic presentation. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {R : Type} [CommRing R] {n s f t : ℕ}

/-- A finite coefficient test preserves the absence of a common nonzero
geometric solution, in arbitrary characteristic. -/
theorem jointZeros_onlyOrigin_tests (Q : Fin s → Poly R n) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈H, φ a=0 ↔ ψ a=0) →
      ((∀ x : Vec k n,(∀ i,eval₂ φ x (Q i)=0) → x=0) ↔
        ∀ x : Vec l n,(∀ i,eval₂ ψ x (Q i)=0) → x=0) := by
  choose H test using fun j : Fin n ↦ chartSolubility_tests (X j) Q
  refine ⟨Finset.univ.biUnion H,?_⟩
  intro k l _ _ _ _ φ ψ same
  have eq (j : Fin n) : (∃ x : Vec k n, (∀ i,eval₂ φ x (Q i)=0) ∧ x j≠0) ↔
      ∃ x : Vec l n, (∀ i,eval₂ ψ x (Q i)=0) ∧ x j≠0 := by
    simpa only [eval₂_X] using test j k l φ ψ (fun _ h ↦ same _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩))
  constructor
  · intro h x hx
    funext j
    by_contra nz
    obtain ⟨y,hy,ny⟩ := (eq j).mpr ⟨x,hx,nz⟩
    exact ny (congrFun (h y hy) j)
  · intro h x hx
    funext j
    by_contra nz
    obtain ⟨y,hy,ny⟩ := (eq j).mp ⟨x,hx,nz⟩
    exact ny (congrFun (h y hy) j)

/-- Independence is the absence of a nonzero coefficient vector solving
the finite linear system given by the original monomial supports. -/
theorem polynomialIndependence_reductionTests (Q : Fin f → Poly R t) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈H, φ a=0 ↔ ψ a=0) →
      (LinearIndependent k (fun i ↦ map φ (Q i)) ↔ LinearIndependent l (fun i ↦ map ψ (Q i))) := by
  let S := Finset.univ.biUnion fun i ↦ (Q i).support
  let e := (Fintype.equivFin ↥S).symm
  let P (j : Fin (Fintype.card ↥S)) : Poly R f := ∑ i, X i * C ((Q i).coeff (e j).val)
  have criterion {k : Type} [Field k] (φ : R →+* k) :
      (∀ a : Vec k f, (∀ j,eval₂ φ a (P j)=0) → a=0) ↔ LinearIndependent k (fun i ↦ map φ (Q i)) := by
    let comb (a : Vec k f) := ∑ i, a i • map φ (Q i)
    have entries (a : Vec k f) j : (comb a).coeff (e j).val=eval₂ φ a (P j) := by
      change _=eval₂Hom φ a _
      simp [comb,P,coeff_map,AddMonoidAlgebra.coeff_smul,smul_eq_mul]
    have test (a : Vec k f) : (∀ j,eval₂ φ a (P j)=0) ↔ comb a=0 := by
      constructor
      · intro h
        ext v
        change (comb a).coeff v=0
        by_cases mem : v∈S
        · obtain ⟨j,hj⟩ := e.surjective ⟨v,mem⟩
          simpa only [←entries,hj] using h j
        have off (i) : (Q i).coeff v=0 := notMem_support_iff.mp fun h ↦
          mem (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
        simp [comb,AddMonoidAlgebra.coeff_smul,coeff_map,off]
      · intro h j
        rw [←entries,h]
        rfl
    rw [Fintype.linearIndependent_iff]
    exact ⟨fun h a ha i ↦ congrFun (h a ((test a).mpr ha)) i,
      fun h a ha ↦ funext (h a ((test a).mp ha))⟩
  obtain ⟨H,uniform⟩ := jointZeros_onlyOrigin_tests P
  exact ⟨H,fun k l _ _ _ _ φ ψ same ↦ (criterion φ).symm.trans ((uniform k l φ ψ same).trans (criterion ψ))⟩

def normalFrameEntry (A : Matrix (Fin s) (Fin n) R) (i : Fin s) : Poly R n := ∑ j,C (A i j)*X j

/-- The equation reconstructed from the original displacement variables,
an arbitrary rectangular presentation matrix, the outputs and the residual. -/
def normalFramePolynomial (A : Matrix (Fin (f+t)) (Fin n) R) (Q : Fin f → Poly R t)
    (G : Poly R t) : Poly R n :=
  (∑ i,normalFrameEntry A (i.castAdd t) * aeval (normalFrameEntry A ∘ Fin.natAdd f) (Q i))+
    aeval (normalFrameEntry A ∘ Fin.natAdd f) G

theorem normalFramePolynomial_map {E : Type} [CommRing E] (φ : R →+* E)
    (A : Matrix (Fin (f+t)) (Fin n) R) (Q : Fin f → Poly R t) (G : Poly R t) :
    map φ (normalFramePolynomial A Q G)=normalFramePolynomial (A.map φ) (fun i ↦ map φ (Q i)) (map φ G) := by
  have entries (i : Fin (f+t)) : map φ (normalFrameEntry A i)=normalFrameEntry (A.map φ) i := by simp [normalFrameEntry]
  simp only [normalFramePolynomial,map_add,map_sum,map_mul,map_aeval_eq_aeval_map_map,Function.comp_apply,entries]
  rfl

theorem normalFramePolynomial_eval {k : Type} [Field k] (A : Matrix (Fin (f+t)) (Fin n) k)
    (Q : Fin f → Poly k t) (G : Poly k t) (x : Vec k n) :
    eval x (normalFramePolynomial A Q G)=dot (front (n:=t) (A*ᵥx)) (fun i ↦ eval (back (m:=f) (A*ᵥx)) (Q i))+
      eval (back (m:=f) (A*ᵥx)) G := by
  have entry (i : Fin (f+t)) : eval x (normalFrameEntry A i) = (A*ᵥx) i := by simp [normalFrameEntry,mulVec,dotProduct]
  have subst (q : Poly k t) : eval x (aeval (normalFrameEntry A ∘ Fin.natAdd f) q)=eval (back (m:=f) (A*ᵥx)) q := by
    change aeval (R:=k) x (aeval _ q)=_
    rw [comp_aeval_apply]
    exact congrArg (fun w : Vec k t ↦ eval w q) (funext fun j ↦ entry _)
  simp only [normalFramePolynomial,map_add,map_sum,map_mul,entry,subst,dot,front]

end DimensionGrowth
