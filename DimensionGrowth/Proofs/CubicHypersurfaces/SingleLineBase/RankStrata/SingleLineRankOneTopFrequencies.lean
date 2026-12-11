/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneFibreDimensions
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourConicSpan
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreEndpointStrata
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily

/-! Affine frequency directions on every top component of the exceptional
four-output fibre. Further constructible endpoint deletions are allowed. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineRankOneQuadric
open ExceptionalFour (centreChart centreChart_covers conic_normalDirections)
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

omit [IsAlgClosed k] [NeZero (2:k)] in
private theorem conic_chart_of_frequency (G : Poly k 4) (hom : G.IsHomogeneous 3) (p v : Vec k 4)
    (indep : ¬∃ c : k,v=c • output p) (q : Vec k (4+2))
    (mem : q∈twoEndpointFiber (normal G hom) p v) (on : front q 1≠0)
    (zero : ((back q 0+back q 1) • front q+back q 1 • p) 1=0) :
    let U := -(v 1)/p 1^2
    let α := -(v 0+U*p 0^2)/U
    p 1≠0 ∧ U≠0 ∧ α≠0 ∧ ∃ ρ X Z W : k,ρ≠0 ∧ q=centreChart p U ρ X Z W ∧ X^2=α*ρ*(1-ρ) := by
  obtain ⟨py,U,r,x,z,w,nu,nr,n1,eq,_,_⟩ := centreChart_covers p q mem.1 on zero
  obtain ⟨conic,y,third,fourth⟩ := (centreChart_mem_iff G hom p v py U r x z w nu nr n1).mp (eq ▸ mem)
  have fixed : -(v 1)/p 1^2=U := by rw [y,neg_neg];field_simp
  dsimp only
  rw [fixed]
  refine ⟨py,nu,?_,r,x,z,w,nr,eq,conic⟩
  intro van
  apply indep
  have first := neg_eq_zero.mp ((div_eq_zero_iff.mp van).resolve_right nu)
  refine ⟨-U,funext fun i ↦ ?_⟩
  fin_cases i
  · change v 0= -U*p 0^2;linear_combination first
  · change v 1= -U*p 1^2;linear_combination y
  · change v 2= -U*(p 1*p 0);linear_combination third
  · change v 3= -U*(p 1*p 2);linear_combination fourth

/-- The true coefficient image (r H(t+p),t) spans four affine
directions on every three-dimensional top component outside the codimension-three base locus and at least three on all three-dimensional top components. -/
theorem masked_topDirections (G : Poly k 4) (hom : G.IsHomogeneous 3) (three : (3:k)≠0) (p v : Vec k 4)
    (S : Set (Vec k (4+2))) (cx : ∃ b,complexity S b)
    (masked : ∀ q∈S,q∈twoEndpointFiber (normal G hom) p v ∧ front q 1≠0)
    (dim : affineDim S=3) (T : Set (Vec k (4+2))) (top : topComponent S T 3) :
    let r := finrank k (outputDirections (segreEndpointCoefficients (normal G hom) p) T)
    3≤r ∧ (Fin.append p v∉badBase G hom → 4≤r) := by
  let M := normal G hom
  let D := segreEndpointCoefficients M p
  constructor
  · let polys (i : Fin (4+4)) : Poly k (4+2) :=
      aeval (Fin.append (fun j ↦ C ((Fin.append p v) j)) (X : Fin (4+2) → Poly k (4+2))) (twoEndpointOutputPolynomials M i)
    have val (q : Vec k (4+2)) : (fun i ↦ eval q (polys i))=D q := by
      have eq := twoEndpointOutputPolynomials_eval (RingHom.id k) M (Fin.append p v) q
      simp only [MvPolynomial.map_id,show front (Fin.append p v)=p from funext (Fin.append_left p v)] at eq
      have read : (fun j ↦ eval q ((Fin.append (fun j ↦ C ((Fin.append p v) j)) (X : Fin (4+2) → Poly k (4+2))) j))=
          Fin.append (Fin.append p v) q := by
        funext j;cases j using Fin.addCases <;> simp
      funext i
      change aeval (R:=k) q (aeval _ _)=_
      rw [comp_aeval_apply]
      simp only [aeval_eq_eval,read]
      exact congrFun eq i
    have inj : Set.InjOn D S := by
      intro x hx y hy eq
      apply twoEndpointFiber_injOn M p v (masked x hx).1 (masked y hy).1
      exact Prod.ext (funext fun i ↦ by simpa only [D,segreEndpointCoefficients,Fin.append_left] using congrFun eq (i.castAdd 4))
        (funext fun i ↦ by simpa only [D,segreEndpointCoefficients,Fin.append_right] using congrFun eq (i.natAdd 4))
    have fin (y : Vec k 8) : {q | q∈S ∧ (fun i ↦ eval q (polys i))=y}.Finite :=
      Set.Subsingleton.finite (fun x hx z hz ↦ inj hx.1 hz.1 ((val x).symm.trans (hx.2.trans (hz.2.symm.trans (val z)))))
    have result := finiteOutput_topComponent_span S T polys cx dim top fin
    rw [show (fun x i ↦ eval x (polys i))=D from funext val] at result
    exact result
  intro good
  let y := Fin.append p v
  have fy : front (n:=4) y=p := funext (Fin.append_left p v)
  have byv : back (m:=4) y=v := funext (Fin.append_right p v)
  have indep : ¬∃ c : k,v=c • output p := by
    rintro ⟨c,hc⟩
    apply good (Or.inl ⟨c,?_⟩)
    rw [show back (m:=4) (Fin.append p v)=v from byv,show front (n:=4) (Fin.append p v)=p from fy,normal_value,hc]
  by_cases ordinary : y∈(projection G hom).ordinaryBase
  · have keep : S⊆twoEndpointFiber M (front (n:=4) y) (back (m:=4) y) := fun q h ↦ fy ▸ byv ▸ (masked q h).1
    have all := ((projection G hom).ordinaryGeometry three y ordinary S keep).2 T top
    rw [fy] at all
    exact all
  have small : dimAtMost (regular G hom p v) 2 := by
    by_contra ns
    have large := affineDim_ge_succ_of_not_dimAtMost (a:=2) _ ns
    rw [←fy,←byv] at large
    exact good ((regular_alternatives G hom y large).resolve_left ordinary)
  let cut (q : Vec k (4+2)) := ((back q 0+back q 1) • front q+back q 1 • p) 1
  let W := {q ∈ S∩T | cut q=0}
  have dense := topIntersection_ideal dim top
  have full : affineDim (S∩T)=3 := by
    change ringKrullDim (Poly k (4+2) ⧸ vanishingIdeal k (S∩T))=_
    rw [dense];exact top.2.2.1
  have bound : 3≤affineDim W := by
    apply affineDim_ge_succ_of_not_dimAtMost (a:=2) W
    intro narrow
    have union := dimAtMost_union narrow small
    have sub : S∩T⊆W∪{q∈twoEndpointFiber M p v | cut q≠0} := by
      intro q h
      by_cases zero : cut q=0
      · exact Or.inl ⟨h,zero⟩
      · exact Or.inr ⟨(masked q h.1).1,zero⟩
    have cap := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost union)
    rw [full] at cap
    exact (by decide : ¬(3:WithBot ℕ∞)≤2) cap
  obtain ⟨q₀,h₀⟩ : W.Nonempty := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at bound
    exact (by decide : ¬(3:WithBot ℕ∞)≤⊥) bound
  let U := -(v 1)/p 1^2
  let α := -(v 0+U*p 0^2)/U
  have points (q) (hq : q∈W) := conic_chart_of_frequency G hom p v indep q (masked q hq.1.1).1 (masked q hq.1.1).2 hq.2
  have sample := points q₀ h₀
  let b : Poly k 6 := X ((0:Fin 2).natAdd 4)
  let r : Poly k 6 := X ((1:Fin 2).natAdd 4)
  let A : Chart k 6 := ⟨[(b+r)*X ((1:Fin 4).castAdd 2)+r*C (p 1)],[]⟩
  have ac : W=(S∩T)∩A.carrier := by
    ext q;change (_ ∧ cut q=0) ↔ _
    simp [A,Chart.carrier,b,r,cut,front,back,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  obtain ⟨d,dc⟩ := cx
  obtain ⟨e,tc⟩ := zeroLocus_complexity (vanishingIdeal k T)
  obtain ⟨f,fc⟩ := A.exists_bound
  have wc : ∃ b,complexity W b := ⟨_,ac ▸ (dc.inter (top.1 ▸ tc)).inter (Chart.complexity_carrier fc)⟩
  have spans := conic_normalDirections p U α sample.1 sample.2.1 sample.2.2.1 W wc bound (fun q h ↦ (points q h).2.2.2)
  let L := LinearMap.funLeft k k (Fin.natAdd 4 : Fin 4 → Fin (4+4))
  have le : outputDirections (front (m:=4) (n:=2)) W≤(outputDirections D T).map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨D x-D y,Submodule.subset_span ⟨x,hx.1.2,y,hy.1.2,rfl⟩,?_⟩
    rw [map_sub]
    have read (q) : L (D q)=front (n:=2) q := funext (Fin.append_right _ _)
    rw [read,read]
  have ranks := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le L _)
  have size : finrank k (outputDirections (front (m:=4) (n:=2)) W)=4 :=
    (congrArg (fun V : Submodule k (Vec k 4) ↦ finrank k V) spans).trans (by rw [finrank_top,finrank_fin_fun])
  exact size.ge.trans ranks

end DimensionGrowth.SingleLineRankOneQuadric
