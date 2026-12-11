/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanningSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.MarkedSectionOpen
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AmbientMarkedThreeSpace

/-! A single component may be tested on a graph chosen in an arbitrary
open. If this component were the only one containing the inner image,
geometric irreducibility of its one chosen cut would contradict the
two-component calculation on the marked section. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.SpanningCubicProjection

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n s δ : ℕ}
variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

theorem fiveMarks_principalOpen (P : SpanningCubicProjection F S p)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (positive : 0<s) (degree : coneDegree P.imageClosure s δ) (high : 5≤δ) :
    ∃ D : Poly k (4*s), D≠0 ∧ ∀ W, eval W D≠0 → ∃ T, P.fiveMarks (chartSectionMap e W) T := by
  classical
  have size : 4+s=n := by simpa using Fintype.card_congr e
  let U := Fin.tail '' (P.frame ⁻¹' S)
  let I := vanishingIdeal k U
  let J := Ideal.span {P.quadric,P.residual}
  obtain ⟨prime,spans⟩ := innerProjection_imageGeometry P.component.2.1 P.spans
  let _ : I.IsPrime := prime
  have same : vanishingIdeal k P.imageClosure=I := IsPrime.vanishingIdeal_zeroLocus I
  have closed : closedCone P.imageClosure := ⟨by change zeroLocus k _=_; rw [same]; rfl,fun t _ ↦ P.imageClosure_scale t⟩
  have span : Submodule.span k P.imageClosure=⊤ := top_unique
    (spans ▸ Submodule.span_mono (zeroLocus_vanishingIdeal_le U))
  obtain ⟨g,proper,avoided⟩ := componentAvoidancePolynomial (D:=J) prime
  let B := {v∈P.imageClosure | eval v g=0}
  have small : dimAtMost B s := primeSet_boundaryDimension (S:=U) prime
    (P.image_dimension.trans (congrArg _ (show n-3=s+1 by omega))) proper
  obtain ⟨D,nD,all⟩ := principalOpen_of_denseConstructible (fivePointFrame_constructible I g e) (by
    intro A nz
    obtain ⟨W,c,T,test,nc,card,marks⟩ := grassmannOpen_degreePoints e positive closed (same.symm ▸ prime)
      span degree (by omega) A nz B small
    obtain ⟨x,inside⟩ := Function.Embedding.exists_of_card_le_finset (α:=Fin 5) (s:=T)
      (by simpa only [Fintype.card_fin,card] using high)
    have inc (i : Fin 5) := marks (x i) (inside (Set.mem_range_self i))
    refine ⟨W,⟨x,(inc 0).2.2.2.trans_ne nc,fun i ↦ ?_⟩,test⟩
    obtain ⟨inZ,outside,graph,head⟩ := inc i
    exact ⟨inZ,fun zero ↦ outside ⟨inZ,zero⟩,graph,head.trans (inc 0).2.2.2.symm⟩)
  refine ⟨D,nD,fun W good ↦ ?_⟩
  obtain ⟨x,nx,marks⟩ := all W good
  let T := Finset.univ.map x
  apply P.fiveMarks_of_vectors (chartSectionMap e W) (chartSectionMap_injective e W) T (by simp [T])
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨on,away,graph,head⟩ := marks i
    refine ⟨fun zero ↦ (head.trans_ne nx) (congrFun zero _),(chartSectionMap_range e W).ge graph,on,?_⟩
    intro H minH
    refine ⟨fun point ↦ ?_,fun contains ↦ contains on⟩
    apply zeroLocus_anti_mono (K:=k)
    by_contra notBelow
    exact away (point g (avoided H minH notBelow))
  · intro v hv w hw lin
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨u,scale⟩ := Submodule.mem_span_singleton.mp lin
    have val := congrFun scale (e (.inl 0))
    change u*(x a (e (.inl 0)))=x b (e (.inl 0)) at val
    rw [(marks a).2.2.2,(marks b).2.2.2] at val
    have one : u=1 := mul_right_cancel₀ nx (val.trans (one_mul _).symm)
    simpa only [one,one_smul] using scale.symm

/-- A possibly different good graph for each single ambient component
suffices. There is no requirement of openness, constructibility or
simultaneous irreducibility for these component cuts. -/
theorem twoComponents_of_denseIntegralSections (P : SpanningCubicProjection F S p)
    (dim : affineDim S=↑(n-3)) (e : Fin 4 ⊕ Fin (s+1) ≃ Fin n)
    (degree : coneDegree P.imageClosure (s+1) δ) (high : 5≤δ)
    (sections : ∀ J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes, P.imageClosure⊆zeroLocus k J →
      ∀ A : Poly k (4*(s+1)), A≠0 → ∃ W, eval W A≠0 ∧
        (J.map (linearPullback (chartSectionMap e W)).toRingHom).radical.IsPrime) :
    ∃ I∈(Ideal.span {P.quadric,P.residual}).minimalPrimes, ∃ J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes,
      I≠J ∧ P.imageClosure⊆zeroLocus k I ∧ P.imageClosure⊆zeroLocus k J := by
  classical
  have size : 4+(s+1)=n := by simpa using Fintype.card_congr e
  obtain ⟨⟨I,mI,zI⟩,_⟩ := P.componentBoundary (by omega : s+1+4=n)
  by_contra! none
  have unique (J) (mJ : J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes)
      (zJ : P.imageClosure⊆zeroLocus k J) : I=J := by
    by_contra ne
    exact none I mI J mJ ne zI zJ
  obtain ⟨A,nA,marked⟩ := P.fiveMarks_principalOpen e (Nat.succ_pos _) degree high
  obtain ⟨B,nB,reduced⟩ := P.reducedThreeSpaceOpen dim e
  obtain ⟨C,nC,spans⟩ := P.componentSpanningOpen e
  obtain ⟨W,active,irr⟩ := sections I mI zI (A*B*C) (mul_ne_zero (mul_ne_zero nA nB) nC)
  simp only [map_mul,mul_ne_zero_iff] at active
  obtain ⟨T,hT⟩ := marked W active.1.1
  obtain ⟨nq,rel,red,_⟩ := reduced W active.1.2
  obtain ⟨J,mJ,K,mK,ne,zJ,zK,_⟩ := P.markedSection_twoAmbient (by omega) _ hT nq rel red
    (fun H mH zH ↦ ⟨unique H mH zH ▸ irr,spans W active.2 H zH⟩)
  exact ne ((unique J mJ zJ).symm.trans (unique K mK zK))

end DimensionGrowth.SpanningCubicProjection
