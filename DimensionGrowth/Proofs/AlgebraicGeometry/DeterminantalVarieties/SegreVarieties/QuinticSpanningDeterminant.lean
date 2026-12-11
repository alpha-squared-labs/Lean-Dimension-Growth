/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreDoublePencil
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanNineVariables

/-! The degree-five equality case of the classification for a spanning singular component. The two
projections supply a single Segre matrix frame for the hyperplane equation, both residual
quadrics, and the discriminant. Its row shear gives a ternary determinant in the original eight
variables. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- The original cubic of the eight-variable quintic branch is already
a linear section of the three-by-three determinant. -/
theorem SpanningCubicProjection.quintic_eight_determinant {F : Poly k 8} {S : Set (Vec k 8)} {p : Vec k 8}
    (P : SpanningCubicProjection F S p) (full : effective F=8) (point : p∈S)
    (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p)=4) (quintic : coneDegree S 3 5) :
    ∃ H : Vec k 8 →ₗ[k] Mat k 3,∀ x,eval x F=(H x).det := by
  obtain ⟨E,_,_,_,_,N,model,t,L,A,B,C₀,lin,qa,qb,hc,proper,qs,gs,cut,_,_,data,α,β,nα,nβ,factor⟩ :=
    P.quintic_eight_rankOne full point smooth quintic
  obtain ⟨M,rows,lead⟩ := segreThreefold_leadingCoordinates N model lin α β nα nβ factor
  have nz : L≠0 := fun h ↦ proper (h ▸ Ideal.zero_mem _)
  let D := L*C₀-B*A
  have quartic : D.IsHomogeneous 4 := (lin.mul hc).sub (qb.mul qa)
  have sing (s t : k) (b : Vec k 3) : M.symm (of ![s • b,t • b])∈singularCone D := by
    apply cut
    refine (rows _).mpr ⟨![s,t],b,?_⟩
    rw [M.apply_symm_apply]
    funext i
    fin_cases i <;> rfl
  let π : Vec k 8 →ₗ[k] Vec k 6 := LinearMap.pi fun i ↦ LinearMap.proj i.succ.succ
  let u : Dual k (Vec k 8) := LinearMap.proj 0
  let v : Dual k (Vec k 8) := LinearMap.proj ((0:Fin 7).succ)
  let G := innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀)
  have value (z : Vec k 8) : eval z G=u z*(v z*eval (π z) L+eval (π z) A)+v z*eval (π z) B+eval (π z) C₀ := by
    have h := innerProjectionForm_eval (innerProjectionForm L A) (innerProjectionForm B C₀) (u z) (Fin.cons (v z) (π z))
    have split : Fin.cons (u z) (Fin.cons (v z) (π z))=z := by
      change Fin.cons (z 0) (Fin.cons (Fin.tail z 0) (Fin.tail (Fin.tail z)))=z
      simp only [Fin.cons_self_tail]
    rw [split,innerProjectionForm_eval,innerProjectionForm_eval] at h
    exact h.trans (by ring)
  have choose (Q S₀ : Poly k 6) (hq : Q.IsHomogeneous 2) (hs : S₀.IsHomogeneous 2)
      (uv vu : Dual k (Vec k 8)) (disc : L*C₀-S₀*Q=D)
      (row : ∀ w : Vec k 6,M w 0 0=0 → ∀ b : Vec k 3,eval (M.symm (of ![(0:Vec k 3),b])) (polar Q w)=0)
      (col : ∀ w : Vec k 6,M w 0 0=0 → ∀ (a : Vec k 2) (b : Vec k 3),b 0=0 → eval (M.symm (vecMulVec a b)) (polar S₀ w)=0)
      (orig : ∀ z,eval z G=uv z*(vu z*eval (π z) L+eval (π z) Q)+vu z*eval (π z) S₀+eval (π z) C₀) :
      ∃ T : Vec k 8 →ₗ[k] Mat k 3,∀ z,eval z G=(T z).det := by
    obtain ⟨l,m,hQ⟩ := segreThreefold_rowQuadric M hq row
    obtain ⟨c,hS⟩ := segreThreefold_columnQuadric M hs col
    obtain ⟨T,val⟩ := segreThreefold_pencilDeterminant M lin nz hq hs lead (disc ▸ quartic)
      (disc ▸ sing) l m c hQ hS π uv vu
    exact ⟨T,fun z ↦ (orig z).trans (val z)⟩
  have pencil : ∃ T : Vec k 8 →ₗ[k] Mat k 3,∀ z,eval z G=(T z).det := by
    rcases segreThreefold_sectionPolars M rows lin qa qb lead proper data cut with ⟨r,s⟩ | ⟨r,s⟩
    · exact choose A B qa qb u v rfl r s value
    · exact choose B A qb qa v u (by dsimp [D];ring) r s (fun z ↦ (value z).trans (by ring))
  obtain ⟨T,values⟩ := pencil
  let U := doubleCentreFrame E t
  have pulls : linearPullback U.toLinearMap (innerProjectionForm P.quadric P.residual)=G :=
    doubleCentreFrame_equation E t _ _ _ _ _ _ qs gs
  let V := U.trans P.frame
  refine ⟨T.comp V.symm.toLinearMap,fun x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := V.surjective x
  change eval (P.frame (U z)) F=(T (V.symm (V z))).det
  rw [V.symm_apply_apply]
  calc
    _=eval (U z) (linearPullback P.frame.toLinearMap F) := (eval_linearPullback P.frame.toLinearMap (U z) F).symm
    _=eval (U z) (innerProjectionForm P.quadric P.residual) := congrArg (eval (U z)) P.equation
    _=eval z (linearPullback U.toLinearMap (innerProjectionForm P.quadric P.residual)) := (eval_linearPullback ..).symm
    _=(T z).det := (congrArg (eval z) pulls).trans (values z)

/-- Construction on every vertex-free base with a spanning singular
component of projective codimension four; it uses no general
minimal-degree classification in degrees at least four. -/
theorem spanningCubicDeterminantConstruction_unconditional : spanningCubicDeterminantConstruction := by
  intro k _ _ _ n F S hom irr full high comp spans dim _
  by_cases hn : 9≤n
  · exact spanningSingular_nine_determinant hom irr full hn comp spans dim
  obtain rfl : n=8 := by omega
  obtain ⟨δ,degree,five⟩ := spanningCone_exists_degree_ge_codimension comp.1 comp.2.1 spans (d:=3) (c:=4) dim rfl
  by_cases six : 6≤δ
  · exact spanningSingular_determinant_of_six hom irr full high comp spans dim degree six
  obtain rfl : δ=5 := by omega
  obtain ⟨p,hp,np,_,smooth⟩ := spanningSet_regularCentre (n:=7) (d:=4) comp.2.1 spans dim
    (A:=1) (fun h ↦ comp.2.1.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  obtain ⟨P⟩ := spanningCubicProjection_exists (n:=7) hom irr full (by decide) comp spans dim hp np
  exact P.quintic_eight_determinant full hp smooth degree

/-- The geometric part of `Claim.ambientSpanRecognition` for all original vertex spaces. -/
theorem ambientSpan_geometry {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (geo : geoForm 3 F) (cod : singularCodim F 3) (span : spanCase F 0) :
    effective F≤9 ∧ (8≤effective F → detHigh (geometric F)) :=
  ambientSpan_geometry_of_determinantConstruction spanningCubicDeterminantConstruction_unconditional geo cod span

/-- The sharp original-height estimate throughout the geometrically
recognized high-effective-range, with arbitrary vertex. -/
theorem ambientSpan_high_sharp (determinants : Claim.determinantAndSections)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ spanCase F 0 ∧ 8≤effective F) := by
  obtain ⟨c,pos,bound⟩ := determinants K n
  exact ⟨c,pos,fun F geo B hB ⟨cod,span,high⟩ ↦ bound F geo B hB ((ambientSpan_geometry geo cod span).2 high)⟩

/-- Over each fixed number field, the ambient-span count follows from the determinant and
hyperplane section bounds and the bounds for cubic cones with base dimension at most five. The
geometric recognition is unconditional. -/
theorem ambientSpanRecognition_of_counts (determinants : Claim.determinantAndSections) (small : Claim.basesThroughFive) :
    Claim.ambientSpanRecognition :=
  ambientSpanRecognition_of_determinantConstruction spanningCubicDeterminantConstruction_unconditional determinants small

end DimensionGrowth
