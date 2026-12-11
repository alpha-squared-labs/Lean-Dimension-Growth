/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.DoubleCentreLeadingSection
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicColumnFrame
import all DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollBlocks
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents

/-! In the remaining eight-variable equality case the projected
threefold is the full Segre P¹ × P² in its six original vector
coordinates. No conical cubic scroll is left. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- A nonconical quartic singular along a spanning integral cubic
threefold forces the threefold itself to be the full rank-one matrix
locus in a linear frame. -/
theorem cubicThreefold_singularQuartic_segre {W : Set (Vec k 6)} (closed : closedCone W)
    (prime : (vanishingIdeal k W).IsPrime) (spans : Submodule.span k W=⊤) (degree : coneDegree W 3 3)
    {D : Poly k 6} (quartic : D.IsHomogeneous 4) (cut : W⊆singularCone D) (full : effective D=6) :
    ∃ E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k,
      ∀ x,x∈W ↔ ∃ (s t : k) (u : Vec k 3),E x 0=s • u ∧ E x 1=t • u := by
  have dim : affineDim W=↑(3+1 : ℕ) :=
    coneDimension_of_dimDegree _ (spanningCone_projectiveIdeal closed prime spans (by decide)) degree
  obtain ⟨H,rows,move⟩ := minimalCubic_columnFrame (d:=3) closed prime spans degree
  let V := (Fintype.linearCombination k (fun i ↦ pderiv i D)).ker
  have hV : finrank k V=0 := by
    have rk : effective D+finrank k V=6 := (vertex_kernel_rank D).2
    omega
  have ker : H.ker≤V := codimTwoQuartic_translationVertex (d:=3) closed prime spans dim quartic cut H.ker move
  have inj := LinearMap.ker_eq_bot.mp (bot_unique (ker.trans (Submodule.finrank_eq_zero.mp hV).le))
  have dims : finrank k (Vec k 6)=finrank k (Matrix (Fin 2) (Fin 3) k) := by
    change finrank k (Vec k 6)=finrank k (Fin 2 → Vec k 3)
    simp [finrank_pi_fintype]
  let E := LinearEquiv.ofBijective H ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj⟩
  let a (_ : Fin 3) := 1
  let L : Vec k 6 ≃ₗ[k] ((i : Fin 3) → Fin (a i+1) → k) := E.trans (Matrix.transposeLinearEquiv _ _ _ _)
  let T := scrollParameters a L
  have params (x : Vec k 6) : x∈T ↔ ∃ (s t : k) (u : Vec k 3),E x 0=s • u ∧ E x 1=t • u := by
    constructor
    · rintro ⟨s,t,u,h⟩
      refine ⟨s,t,u,funext fun i ↦ ?_,funext fun i ↦ ?_⟩
      · have hi := h i 0
        change E x 0 i=u i*s^(1-0)*t^0 at hi
        simpa [mul_comm] using hi
      · have hi := h i 1
        change E x 1 i=u i*s^(1-1)*t^1 at hi
        simpa [mul_comm] using hi
    · rintro ⟨s,t,u,first,second⟩
      refine ⟨s,t,u,fun i j ↦ ?_⟩
      change E x j i=_
      fin_cases j
      · simpa [a,mul_comm] using congrFun first i
      · simpa [a,mul_comm] using congrFun second i
  have sub : W⊆T := fun x hx ↦ (params x).mpr (cubicColumns_parameters (H x) (rows x hx))
  have upper := affineDim_le_of_dimAtMost (scrollParameter_dimension a L)
  have eq : W=T := closedSet_eq_of_topDimension sub closed.1 (ScrollBlocks.parameterIdeal_prime a L) dim upper
  exact ⟨E,fun x ↦ eq.symm ▸ params x⟩

/-- The only possible quintic source in the vertex-free eight-variable
case projects twice to the full Segre threefold. The same original
frames supply a squarefree quartic in all six matrix coordinates. -/
theorem SpanningCubicProjection.quintic_eight_segre {F : Poly k 8} {S : Set (Vec k 8)} {p : Vec k 8}
    (P : SpanningCubicProjection F S p) (full : effective F=8) (point : p∈S)
    (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p)=4) (quintic : coneDegree S 3 5) :
    ∃ (E : Vec k 7 ≃ₗ[k] Vec k 7) (q : Vec k 8),q∈S ∧ q∉k ∙ p ∧ P.directionMap q=E (Pi.single 0 1) ∧
      let W := zeroLocus k (vanishingIdeal k (Fin.tail '' (E ⁻¹' P.imageClosure)))
      ∃ (M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k),
        (∀ x,x∈W ↔ ∃ (s t : k) (z : Vec k 3),M x 0=s • z ∧ M x 1=t • z) ∧
        ∃ (t : k) (L A B C₀ : Poly k 6),L.IsHomogeneous 1 ∧ A.IsHomogeneous 2 ∧ B.IsHomogeneous 2 ∧ C₀.IsHomogeneous 3 ∧
          L∉vanishingIdeal k W ∧ linearPullback E.toLinearMap P.quadric=innerProjectionForm L A ∧
          linearPullback E.toLinearMap P.residual+(C t*X 0)*linearPullback E.toLinearMap P.quadric=innerProjectionForm B C₀ ∧
          (L*C₀-B*A).IsHomogeneous 4 ∧ W⊆singularCone (L*C₀-B*A) ∧ Squarefree (L*C₀-B*A) ∧ effective (L*C₀-B*A)=6 ∧
          let J := vanishingIdeal k W⊔Ideal.span {L}
          A∉J ∧ B∉J ∧ B*A∈J ∧ ¬J.IsPrime := by
  obtain ⟨E,q,hq,ind,axis,deg,_,closed,prime,span,t,L,A,B,C₀,lin,qa,qb,ch,proper,qsplit,gsplit,quartic,_,cut,sq,low⟩ :=
    P.quinticScroll_discriminantGeometry (d:=3) (by decide) point smooth quintic
  have nl : L≠0 := fun h ↦ proper (h ▸ Ideal.zero_mem _)
  have bound := P.doubleCentre_effective E t lin nl qa qb qsplit gsplit
  have exactRank : effective (L*C₀-B*A)=6 := by omega
  obtain ⟨M,model⟩ := cubicThreefold_singularQuartic_segre closed prime span deg quartic cut exactRank
  have sectionData := P.doubleCentre_nonintegralSection E t lin nl qa qb qsplit gsplit closed (fun _ hx ↦ (cut hx).1)
  exact ⟨E,q,hq,ind,axis,M,model,t,L,A,B,C₀,lin,qa,qb,ch,proper,qsplit,gsplit,quartic,cut,sq,exactRank,sectionData⟩

end DimensionGrowth
