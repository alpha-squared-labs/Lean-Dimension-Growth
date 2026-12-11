/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuadricFibreDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! One ground-field quadratic section removes all positive-dimensional
source fibres of a four-dimensional ternary quadratic system. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- Projective source directions with a given nonzero projective value. -/
def ternaryOutputFibre {k : Type} [Field k] (Q : Fin 4 → Poly k 3) (p : Point k 4) : Set (Point k 3) :=
  {t | ∃ a : k,a≠0 ∧ (fun i ↦ eval t.rep (Q i))=a • p.rep}

private def outputFibreSystem {k : Type} [Field k] (Q : Fin 4 → Poly k 3) (p : Point k 4) : Submodule k (Poly k 3) :=
  (dotProductEquiv k _ p.rep).ker.map (Fintype.linearCombination k Q)

private theorem outputFibreSystem_spec {k : Type} [Field k] (Q : Fin 4 → Poly k 3)
    (quadratic : ∀ i,(Q i).IsHomogeneous 2) (indep : LinearIndependent k Q) (p : Point k 4) :
    let V := outputFibreSystem Q p
    finrank k V=3 ∧ V ≤ Submodule.span k (Set.range Q) ∧ (∀ g∈V,g.IsHomogeneous 2) ∧
      ∀ t∈ternaryOutputFibre Q p,∀ g∈V,t∈hypersurface g := by
  intro V
  let e := Fintype.linearCombination k Q
  let a := dotProductEquiv k _ p.rep
  have injective : Function.Injective e := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    (fun x h ↦ funext (Fintype.linearIndependent_iff.mp indep x h)))
  have r := a.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr p.rep_ne_zero)
  rw [finrank_fin_fun] at r
  have rank : finrank k V=finrank k a.ker := (Submodule.equivMapOfInjective e injective a.ker).finrank_eq.symm
  have incl : V≤Submodule.span k (Set.range Q) := by
    rw [← Fintype.range_linearCombination]
    exact fun _ ⟨v,_,eq⟩ ↦ ⟨v,eq⟩
  refine ⟨by omega,incl,fun g hg ↦ ?_,?_⟩
  · exact (Submodule.span_le.mpr (fun _ ⟨i,eq⟩ ↦ eq ▸ quadratic i) :
      Submodule.span k (Set.range Q)≤homogeneousSubmodule (Fin 3) k 2) (incl hg)
  · rintro t ⟨c,_,eq⟩ g ⟨v,hv,rfl⟩
    change eval t.rep (Fintype.linearCombination k Q v)=0
    have value : eval t.rep (Fintype.linearCombination k Q v)=v ⬝ᵥ (fun i ↦ eval t.rep (Q i)) := by
      simp [Fintype.linearCombination_apply,smul_eq_C_mul,dotProduct]
    rw [value,eq,dotProduct_smul,smul_eq_mul,dotProduct_comm]
    exact mul_eq_zero_of_right c hv

private instance finiteLinearMultiples {k : Type} [Field k] (L : Poly k 3) :
    Module.Finite k (ternaryLinearMultiples L) :=
  Module.Finite.of_fg ((homogeneousSubmodule_fg (Fin 3) k 1).map _)

private theorem multiples_of_commonLine {k : Type} [Field k] (V : Submodule k (Poly k 3))
    (rank : finrank k V=3) (quadratic : ∀ g∈V,g.IsHomogeneous 2) (L : Poly k 3)
    (lin : L.IsHomogeneous 1) (nz : L≠0) (divides : ∀ g∈V,L∣g) :
    V=ternaryLinearMultiples L := by
  have incl : V≤ternaryLinearMultiples L := by
    intro g hg
    obtain ⟨c,eq⟩ := divides g hg
    have top := congrArg (homogeneousComponent 2) (eq.trans (mul_comm ..))
    rw [homogeneousComponent_eq_self (quadratic g hg),component_mul_form lin] at top
    refine ⟨homogeneousComponent 1 c,homogeneousComponent_mem 1 c,?_⟩
    change L * homogeneousComponent 1 c=g
    simpa only [ite_eq_left (by decide : 1≤2),Nat.reduceSub,mul_comm L] using top.symm
  exact Submodule.eq_of_le_of_finrank_eq incl (rank.trans (ternaryLinearMultiples_finrank L nz).symm)

private theorem multiples_of_proportional {k : Type} [Field k] {L M : Poly k 3} (nL : L≠0) (nM : M≠0)
    (c : k) (eq : M=C c*L) : ternaryLinearMultiples M=ternaryLinearMultiples L := by
  have inc : ternaryLinearMultiples M≤ternaryLinearMultiples L := by
    rintro g ⟨q,hq,e⟩
    refine ⟨c • q,(homogeneousSubmodule (Fin 3) k 1).smul_mem c hq,?_⟩
    change M*q=g at e
    change L*(c • q)=g
    rw [← e,eq,smul_eq_C_mul]
    ring
  exact Submodule.eq_of_le_of_finrank_eq inc ((ternaryLinearMultiples_finrank M nM).trans
    (ternaryLinearMultiples_finrank L nL).symm)

/-- Uniformly in the coefficients, a single nonzero quadratic in the
original ground-field span contains the base points and cuts away every
exceptional projective source fibre. Every remaining fibre has at most
four points over the ground field. -/
theorem fourTernary_regularFibres_offQuadric {k : Type} [Field k] (Q : Fin 4 → Poly k 3)
    (quadratic : ∀ i,(Q i).IsHomogeneous 2) (indep : LinearIndependent k Q) :
    ∃ P : Poly k 3,P≠0 ∧ P.IsHomogeneous 2 ∧ P∈Submodule.span k (Set.range Q) ∧
      (∀ t : Vec k 3,(∀ i,eval t (Q i)=0) → eval t P=0) ∧ ∀ p : Point k 4,
      (ternaryOutputFibre Q p \ hypersurface P).Finite ∧ (ternaryOutputFibre Q p \ hypersurface P).ncard≤4 := by
  classical
  let V := outputFibreSystem Q
  let common (p : Point k 4) (L : Poly k 3) := L.IsHomogeneous 1 ∧ L≠0 ∧ ∀ g∈V p,L∣g
  let A := Submodule.span k (Set.range Q)
  have spec := outputFibreSystem_spec Q quadratic indep
  have base (P : Poly k 3) (mem : P∈A) (t : Vec k 3) (zero : ∀ i,eval t (Q i)=0) : eval t P=0 := by
    have sub : A≤(aeval (R:=k) t).toLinearMap.ker := Submodule.span_le.mpr
      (by rintro _ ⟨i,rfl⟩; exact zero i)
    exact sub mem
  have good (p : Point k 4) (regular : ¬∃ L,common p L) (P : Poly k 3) :
      (ternaryOutputFibre Q p \ hypersurface P).Finite ∧ (ternaryOutputFibre Q p \ hypersurface P).ncard≤4 := by
    obtain ⟨rank,_,hom,zeros⟩ := spec p
    have cut := ternaryQuadrics_regularBase (V p) (by rw [rank]; decide) hom (fun L lin nL ↦ by
      by_contra! no
      exact regular ⟨L,lin,nL,no⟩)
    have sub : ternaryOutputFibre Q p \ hypersurface P ⊆ {t : Point k 3 | ∀ g∈V p,t∈hypersurface g} :=
      fun t ht ↦ zeros t ht.1
    exact ⟨cut.1.subset sub,(Set.ncard_le_ncard sub cut.1).trans cut.2⟩
  by_cases bad : ∃ p L,common p L
  · obtain ⟨p,L,lin,nL,div⟩ := bad
    obtain ⟨rank,sub,hom,_⟩ := spec p
    have model := multiples_of_commonLine (V p) rank hom L lin nL div
    have nonzero : V p≠⊥ := fun e ↦ by change finrank k (V p)=3 at rank; rw [e,finrank_bot] at rank; omega
    obtain ⟨P,hP,nP⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
    refine ⟨P,nP,hom P hP,sub hP,base P (sub hP),?_⟩
    intro q
    by_cases other : ∃ M,common q M
    · obtain ⟨M,lM,nM,divM⟩ := other
      obtain ⟨rj,sj,hj,zj⟩ := spec q
      have modelM := multiples_of_commonLine (V q) rj hj M lM nM divM
      obtain ⟨c,_,eq⟩ := fourTernary_contractedLine_unique Q lin lM nL nM (model ▸ sub) (modelM ▸ sj)
      have same := multiples_of_proportional nL nM c eq
      have member : P∈V q := by rw [modelM,same,← model]; exact hP
      have empty : ternaryOutputFibre Q q \ hypersurface P=∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun t h ↦ h.2 (zj t h.1 P member))
      simp [empty]
    · exact good q other P
  · have member : Q 0∈A := Submodule.subset_span (Set.mem_range_self 0)
    exact ⟨Q 0,indep.ne_zero 0,quadratic 0,member,base _ member,fun p ↦
      good p (fun ⟨L,h⟩ ↦ bad ⟨p,L,h⟩) _⟩

end DimensionGrowth
