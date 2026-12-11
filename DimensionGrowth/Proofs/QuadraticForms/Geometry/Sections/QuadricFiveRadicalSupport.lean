/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Support of a free scalar family on the zero level of five independent
ternary radical outputs. A linear condition on the normal displacement
and all radical frequency conditions hold in the original parameters. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem ternaryQuadraticFive_baseHyperplane {k : Type} [Field k] (V : Submodule k (Poly k 3))
    (dim : 5≤finrank k V) (quad : ∀ P∈V,P.IsHomogeneous 2) :
    ∃ l : Dual k (Vec k 3),l≠0 ∧ ∀ x : Vec k 3, (∀ P∈V,eval x P=0) → l x=0 := by
  classical
  by_cases present : ∃ w : Vec k 3,w≠0 ∧ ∀ P∈V,eval w P=0
  · obtain ⟨w,nw,van⟩ := present
    let W := k ∙ w
    have proper : W≠⊤ := by
      intro eq
      have size := finrank_span_singleton (K:=k) nw
      change finrank k W=1 at size
      rw [eq,finrank_top,finrank_fin_fun] at size
      omega
    obtain ⟨l,nl,inside⟩ := W.exists_le_ker_of_lt_top proper.lt_top
    have lw : l w=0 := inside (Submodule.mem_span_singleton_self _)
    let H := homogeneousSubmodule (Fin 3) k 2
    let e : Dual k H := (aeval w).toLinearMap.comp H.subtype
    have six : finrank k H=6 := by
      rw [show H=homogeneousSubmodule (Fin 3) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
        Fintype.card_fin,Nat.multichoose_eq]
      decide
    obtain ⟨i,ni⟩ := Function.ne_iff.mp nw
    have nonzero : e≠0 := by
      intro zero
      have hi : (X i^2 : Poly k 3).IsHomogeneous 2 := by simpa using (isHomogeneous_X k i).pow 2
      have eq := DFunLike.congr_fun zero (⟨X i^2,hi⟩ : H)
      change eval w (X i^2)=0 at eq
      rw [map_pow,eval_X] at eq
      exact ni ((pow_eq_zero_iff (by decide : 2≠0)).mp eq)
    let T := e.ker.map H.subtype
    have d : finrank k T+1=6 := by
      rw [show finrank k T=finrank k e.ker from (Submodule.equivMapOfInjective H.subtype H.injective_subtype e.ker).finrank_eq.symm,
        e.finrank_ker_add_one_of_ne_zero nonzero,six]
    have incl : V≤T := fun P hp ↦ ⟨⟨P,quad P hp⟩,van P hp,rfl⟩
    have eq : V=T := Submodule.eq_of_le_of_finrank_le incl ((show finrank k T=5 by omega).le.trans dim)
    let P := (functionalPolynomial l)^2
    have into : P∈T := ⟨⟨P,by change ((functionalPolynomial l)^2).IsHomogeneous 2;simpa using (functionalPolynomial_hom l).pow 2⟩,
      by change eval w ((functionalPolynomial l)^2)=0;rw [map_pow,eval_functionalPolynomial,lw];norm_num,rfl⟩
    refine ⟨l,nl,fun x hx ↦ ?_⟩
    have z := hx P (eq ▸ into)
    change eval x ((functionalPolynomial l)^2)=0 at z
    rw [map_pow,eval_functionalPolynomial] at z
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp z
  · let l : Dual k (Vec k 3) := LinearMap.proj 0
    have nl : l≠0 := fun eq ↦ (one_ne_zero : (1:k)≠0) (by simpa [l] using DFunLike.congr_fun eq (Pi.single (0:Fin 3) (1:k)))
    exact ⟨l,nl,fun x hx ↦ by rw [show x=0 from by_contra fun nx ↦ present ⟨x,nx,hx⟩,map_zero]⟩

theorem quadricFiveRadical_freeSupport {k : Type} [Field k] {N : ℕ}
    (M : Mat k N) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (ess : quadricZeroCentreTangentEssential M B) (five : M.rank+5≤N) :
    let n := N+3
    ∃ T : Set (Vec (Alg k) (n+n)),complexity T ((n+n)+((n+n)+1)+1) ∧
      codimAtLeast T (N-M.rank+1) ∧ ∀ (d v : Vec k N) (p η : Vec k 3),
      (∀ c : M.mulVecLin.ker, c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0) →
        geomGrid T (Fin.append (Fin.append d p) (Fin.append v η)) := by
  intro n
  let V := (quadricRadicalOutputMap M B).range
  have dim := quadricRadicalOutput_finrank M B ess
  obtain ⟨l,nl,van⟩ := ternaryQuadraticFive_baseHyperplane V (by change 5≤finrank k (quadricRadicalOutputMap M B).range;omega)
    (quadricRadicalOutput_homogeneous M B bh)
  let W := coordinateAnnihilator M.mulVecLin.ker
  let f : Vec k (n+n) →ₗ[k] Vec k 3 := LinearMap.pi fun i : Fin 3 ↦ LinearMap.proj ((i.natAdd N).castAdd n)
  let g : Vec k (n+n) →ₗ[k] Vec k N := LinearMap.pi fun i : Fin N ↦ LinearMap.proj ((i.castAdd 3).natAdd n)
  let J := (l.comp f).prod (W.mkQ.comp g)
  have form (d v : Vec k N) (p η : Vec k 3) : J (Fin.append (Fin.append d p) (Fin.append v η))=(l p,W.mkQ v) := by
    have h : f (Fin.append (Fin.append d p) (Fin.append v η))=p := by funext i;change Fin.append _ _ _=_;rw [Fin.append_left,Fin.append_right]
    have q : g (Fin.append (Fin.append d p) (Fin.append v η))=v := by funext i;change Fin.append _ _ _=_;rw [Fin.append_right,Fin.append_left]
    change (l (f _),W.mkQ (g _))=_
    rw [h,q]
  have sur : Function.Surjective J := by
    rintro ⟨a,e⟩
    obtain ⟨s,hs⟩ := DFunLike.ne_iff.mp nl
    change l s≠0 at hs
    let p := (a/l s) • s
    have hp : l p=a := by simp [p,hs]
    obtain ⟨v,rfl⟩ := W.mkQ_surjective e
    exact ⟨Fin.append (Fin.append (0 : Vec k N) p) (Fin.append v (0:Vec k 3)),(form _ _ _ _).trans (by rw [hp])⟩
  have dims := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_prod,Module.finrank_self,finrank_fin_fun] at dims
  have ann := coordinateAnnihilator_rank M.mulVecLin.ker
  have rk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rk
  have qq := W.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at qq
  change finrank k M.mulVecLin.ker+finrank k W=N at ann
  let T := baseSpace J.ker
  refine ⟨(T : Set _),quadricZeroCentre_linearSpace_complexity T,Or.inr ⟨by omega,?_⟩,?_⟩
  · rw [subspace_affineDim,show finrank (Alg k) T=finrank k J.ker from baseSpace_finrank _]
    exact_mod_cast (show finrank k J.ker≤n+n-(N-M.rank+1) by omega)
  · intro d v p η free
    apply Submodule.subset_span
    refine ⟨_,?_,rfl⟩
    change J (Fin.append (Fin.append d p) (Fin.append v η))=0
    rw [form,Prod.mk_eq_zero]
    refine ⟨van p (fun _ ⟨c,e⟩ ↦ e ▸ (free c).2),(Submodule.Quotient.mk_eq_zero W).mpr ?_⟩
    exact (mem_coordinateAnnihilator _ v).mpr (fun x hx ↦ (dotProduct_comm v x).trans (free ⟨x,hx⟩).1)

end DimensionGrowth
