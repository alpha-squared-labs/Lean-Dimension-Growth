/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadricRulingScalars
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows

/-! On the ordinary ruling of the finite-base quadric cone, a
three-dimensional constructible set of actual scalar solutions projects
densely to the three normal parameters. Both exceptional endpoint values
of λ are included whenever the corresponding output is nonzero. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.FiniteBaseQuadricRuling
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

def normalProjection : Vec k 5 →ₗ[k] Vec k 3 := LinearMap.funLeft k k ![0,1,2]

/-- The first equation comes from the binary-square block. In the
fourth quadratic output we subtract its value at the displacement
times the first equation. -/
structure ScalarSolutions (L Q : Poly k 2) (μ Δ : k) (z : Vec k 5) : Prop where
  first : z 3*(z 0)^2+z 4*(z 0+1)^2= -μ
  last : z 3*(z 0*eval (Fin.tail (normalProjection z)) L+eval (Fin.tail (normalProjection z)) Q)+
    z 4*((z 0+1)*eval (Fin.tail (normalProjection z)) L+eval (Fin.tail (normalProjection z)) Q)= -Δ
  boundary : z 0=0 ∨ z 0+1=0 → eval (Fin.tail (normalProjection z)) Q≠0

omit [IsAlgClosed k] [NeZero (2:k)] in
private theorem dependentInterior {L Q : Poly k 2} {μ Δ : k} {z : Vec k 5}
    (h : ScalarSolutions L Q μ Δ z) (flat : eval (normalProjection z) (denominator L Q)=0) :
    z 0≠0 ∧ z 0+1≠0 := by
  simp only [denominator,tail,eval_rename,map_add,map_mul,map_ofNat,map_one,map_neg,eval_X,neg_eq_zero] at flat
  change z 0*(z 0+1)*_+(2*z 0+1)*eval (Fin.tail (normalProjection z)) Q=0 at flat
  constructor
  · intro hz
    exact h.boundary (Or.inl hz) (by simpa [hz] using flat)
  · intro hz
    have l : z 0= -1 := by linear_combination hz
    apply h.boundary (Or.inr hz)
    rw [hz,mul_zero,zero_mul,zero_add,l] at flat
    rw [show (2:k)*(-1)+1= -1 by ring,neg_one_mul,neg_eq_zero] at flat
    exact flat

omit [IsAlgClosed k] [NeZero (2:k)] in
private theorem independentInjective {L Q : Poly k 2} {μ Δ : k} {u v : Vec k 5}
    (hu : ScalarSolutions L Q μ Δ u) (hv : ScalarSolutions L Q μ Δ v)
    (x : normalProjection u=normalProjection v) (nz : eval (normalProjection v) (denominator L Q)≠0) : u=v := by
  let l := v 0
  let a := eval (Fin.tail (normalProjection v)) L
  let q := eval (Fin.tail (normalProjection v)) Q
  have u₀ : u 0=v 0 := congrFun x 0
  have f := hu.first.trans hv.first.symm
  have g := hu.last.trans hv.last.symm
  rw [u₀] at f
  rw [u₀,x] at g
  change u 3*l^2+u 4*(l+1)^2=v 3*l^2+v 4*(l+1)^2 at f
  change u 3*(l*a+q)+u 4*((l+1)*a+q)=v 3*(l*a+q)+v 4*((l+1)*a+q) at g
  simp only [denominator,tail,eval_rename,map_add,map_mul,map_neg,map_ofNat,map_one,eval_X] at nz
  have den : -(l*(l+1)*a+(2*l+1)*q)≠0 := nz
  have eqb : (u 3-v 3)*(-(l*(l+1)*a+(2*l+1)*q))=0 := by
    linear_combination ((l+1)*a+q)*f-(l+1)^2*g
  have eqr : (u 4-v 4)*(-(l*(l+1)*a+(2*l+1)*q))=0 := by
    linear_combination l^2*g-(l*a+q)*f
  have b := sub_eq_zero.mp ((mul_eq_zero.mp eqb).resolve_right den)
  have r := sub_eq_zero.mp ((mul_eq_zero.mp eqr).resolve_right den)
  funext i
  fin_cases i
  · exact u₀
  · exact congrFun x 1
  · exact congrFun x 2
  · exact b
  · exact r

omit [NeZero (2:k)] in
private theorem dependentFibre {L Q : Poly k 2} {μ Δ : k} (S : Set (Vec k 5))
    (sol : ∀ z∈S,ScalarSolutions L Q μ Δ z) (y : Vec k 3) :
    dimAtMost {z ∈ S | eval (normalProjection z) (denominator L Q)=0 ∧ normalProjection z=y} 1 := by
  let E := {z ∈ S | eval (normalProjection z) (denominator L Q)=0 ∧ normalProjection z=y}
  let G : Fin 5 → Poly k (1+0) :=
    ![C (y 0),C (y 1),C (y 2),(-C μ-X 0*C (y 0+1)^2)*C ((y 0)^2)⁻¹,X 0]
  have inc : E⊆parametrizedImage (a:=0) Set.univ G := by
    rintro z ⟨hz,flat,read⟩
    have z₀ : z 0=y 0 := congrFun read 0
    have n := (dependentInterior (sol z hz) flat).1
    have h := (sol z hz).first
    have re : (-μ-z 4*(y 0+1)^2)*((y 0)^2)⁻¹=z 3 := by
      rw [←z₀]
      field_simp [n]
      linear_combination -h
    refine ⟨fun _ ↦ z 4,Set.mem_univ _,0,?_⟩
    have arg : Fin.append (fun _ : Fin 1 ↦ z 4) (0 : Vec k 0)=(fun _ : Fin 1 ↦ z 4) := by funext i;fin_cases i;rfl
    rw [arg]
    funext i
    fin_cases i
    · exact (eval_C ..).trans z₀.symm
    · exact (eval_C ..).trans (congrFun read 1).symm
    · exact (eval_C ..).trans (congrFun read 2).symm
    · simpa [G] using re
    · exact eval_X ..
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono inc).trans ((parametrizedImage_dimension (a:=0) Set.univ G).trans (by simp [affineDim_univ]))

/-- Dimension three forces density in the normal parameters. Off the
determinantal curve the scalars are uniquely determined. On the curve the
first scalar equation leaves at most one additional parameter. -/
theorem projection_dense (L Q : Poly k 2) (linear : L.IsHomogeneous 1) (quad : Q.IsHomogeneous 2)
    (μ Δ : k) (diff : Δ≠0) (S : Set (Vec k 5)) (cx : ∃ b,complexity S b)
    (sol : ∀ z∈S,ScalarSolutions L Q μ Δ z) (high : 3≤affineDim S) :
    3≤affineDim (normalProjection '' S) := by
  obtain ⟨c,cs⟩ := cx
  let P := linearPullback normalProjection (denominator L Q)
  let U : DimensionGrowth.Chart k 5 := ⟨[],[P]⟩
  let V : DimensionGrowth.Chart k 5 := ⟨[P],[]⟩
  have u (z) : z∈U.carrier ↔ eval (normalProjection z) (denominator L Q)≠0 := by simp [U,P,Chart.carrier,eval_linearPullback]
  have v (z) : z∈V.carrier ↔ eval (normalProjection z) (denominator L Q)=0 := by simp [V,P,Chart.carrier,eval_linearPullback]
  obtain ⟨c₁,cu⟩ := U.exists_bound
  obtain ⟨c₂,cv⟩ := V.exists_bound
  have ud := linearProjection_fibre_dimension (S∩U.carrier) ⟨_,cs.inter (U.complexity_carrier cu)⟩ normalProjection
    (e:=0) (fun _ ↦ dimAtMost_zero_of_finite (Set.Subsingleton.finite fun p hp q hq ↦
      independentInjective (sol p hp.1.1) (sol q hq.1.1) (hp.2.trans hq.2.symm) ((u q).mp hq.1.2)))
  simp only [Nat.cast_zero,add_zero] at ud
  have vd := linearProjection_fibre_dimension (S∩V.carrier) ⟨_,cs.inter (V.complexity_carrier cv)⟩ normalProjection
    (e:=1) (fun y ↦ by
      apply dimAtMost_subset _ (dependentFibre S sol y)
      exact fun z h ↦ ⟨h.1.1,(v z).mp h.1.2,h.2⟩)
  have img : normalProjection '' (S∩V.carrier)⊆
      {x : Vec k 3 | x 0≠0 ∧ x 0+1≠0 ∧ eval x (denominator L Q)=0 ∧ eval x (numerator L Q μ Δ)=0} := by
    rintro _ ⟨z,⟨hz,cut⟩,rfl⟩
    have flat := (v z).mp cut
    have int := dependentInterior (sol z hz) flat
    have eq := scalarEquation L Q μ Δ (normalProjection z) (z 3) (z 4) (sol z hz).first (sol z hz).last
    exact ⟨int.1,int.2,flat,by simpa only [flat,mul_zero] using eq.symm⟩
  have vc := (affineDim_mono img).trans (affineDim_le_of_dimAtMost (dependentParameters_dimension L Q linear quad μ Δ diff))
  have low : dimAtMost (S∩V.carrier) 2 := dimAtMost_of_affineDim_le _ (vd.trans (by
    calc _ ≤ (1: WithBot ℕ∞)+1 := add_le_add_left vc _
         _ = 2 := by norm_num))
  have three : ¬dimAtMost (S∩U.carrier) 2 := by
    intro bounded
    have inc : S⊆(S∩U.carrier)∪(S∩V.carrier) := fun z hz ↦ by
      by_cases zero : eval (normalProjection z) (denominator L Q)=0
      · exact Or.inr ⟨hz,(v z).mpr zero⟩
      · exact Or.inl ⟨hz,(u z).mpr zero⟩
    exact (by decide : ¬(3:WithBot ℕ∞)≤2) (high.trans (affineDim_le_of_dimAtMost (dimAtMost_subset inc (dimAtMost_union bounded low))))
  have ambient := dimAtMost_of_affineDim_le (normalProjection '' S)
    ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 3))
  apply (attainedDimension (j:=2) ambient ?_).2.ge
  intro bound
  exact three (dimAtMost_of_affineDim_le _ (ud.trans ((affineDim_mono
    (Set.image_mono (show S∩U.carrier⊆S from Set.inter_subset_left))).trans (affineDim_le_of_dimAtMost bound))))

theorem scalarSolutions_fourDirections (L Q : Poly k 2) (linear : L.IsHomogeneous 1)
    (quad : Q.IsHomogeneous 2) (nq : Q≠0) (μ Δ : k) (diff : Δ≠0)
    (S : Set (Vec k 5)) (cx : ∃ b,complexity S b) (sol : ∀ z∈S,ScalarSolutions L Q μ Δ z) (high : 3≤affineDim S) :
    outputDirections (fun z ↦ ![z 0,z 1,z 2,z 4*(z 0+1)^2]) S=⊤ :=
  fourDirections S normalProjection (fun z ↦ z 3) (fun z ↦ z 4) L Q linear quad nq μ Δ diff
    (projection_dense L Q linear quad μ Δ diff S cx sol high) (fun z h ↦ (sol z h).first) (fun z h ↦ (sol z h).last)

end DimensionGrowth.FiniteBaseQuadricRuling
