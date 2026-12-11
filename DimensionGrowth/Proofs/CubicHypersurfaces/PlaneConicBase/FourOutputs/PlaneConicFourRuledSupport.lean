/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRuledFrame
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! Joint support of a determinant pencil for the count for a maximal linear singular component. On each
ruling the displacement and its binary frequency parameters vary in six
dimensions. The omitted exceptional parameters lie on explicit proper
hypersurfaces in these charts. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.PlaneConicFour
variable {K : Type} [Field K]

private def pencilMaps : Fin 4 → Fin 8 → Poly K 6 :=
  ![![X 0,X 1,X 2,X 3,X 0*X 4,X 0*X 5,X 2*X 4,X 2*X 5],
    ![X 0,X 1,X 2,X 3,X 4*X 0,X 4*X 1,X 5*X 0,X 5*X 1],
    ![0,0,X 0,X 1,X 2,X 3,X 4,X 5],![0,X 0,0,X 1,X 2,X 3,X 4,X 5]]

private def pencilCuts : Fin 4 → Poly K 6 :=
  ![X 0*(X 0*X 5-X 1*X 4),X 0*(X 0*X 5-X 2*X 4),
    X 2*X 5-X 3*X 4,X 2*X 5-X 3*X 4]

set_option maxHeartbeats 500000 in
private theorem pencilDegrees (i : Fin 4) :
    (pencilCuts (K:=K) i).totalDegree≤3 ∧ ∀ j,(pencilMaps (K:=K) i j).totalDegree≤3 := by
  have two (a b : Fin 6) : ((X a*X b : Poly K 6)).totalDegree≤2 := (totalDegree_mul ..).trans (by simp)
  have det (a b c d : Fin 6) : ((X a*X b-X c*X d : Poly K 6)).totalDegree≤2 :=
    (totalDegree_sub ..).trans (max_le (two ..) (two ..))
  constructor
  · fin_cases i <;> first
    | exact (totalDegree_mul ..).trans (show _+_≤3 from (Nat.add_le_add (totalDegree_X _).le (det ..)))
    | exact (det ..).trans (by decide)
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pencilMaps] <;> exact (two ..).trans (by decide)

private theorem pencilCut_ne (i : Fin 4) : pencilCuts (K:=K) i≠0 := by
  have w (c : Vec K 6) (live : eval c (pencilCuts i)=1) : pencilCuts (K:=K) i≠0 := by
    intro zero
    simp [zero] at live
  fin_cases i
  · exact w ![1,0,0,0,0,1] (by simp [pencilCuts])
  · exact w ![1,0,0,0,0,1] (by simp [pencilCuts])
  · exact w ![0,0,1,0,0,1] (by simp [pencilCuts])
  · exact w ![0,0,1,0,0,1] (by simp [pencilCuts])

private def chartValue (i : Fin 4) (u : Vec K 6) : Vec K 8 := fun j ↦ eval u (pencilMaps i j)

private theorem pencilChartSupports :
    ∃ b,∀ (K : Type) [Field K] [IsAlgClosed K],∃ V W : Set (Vec K 8),
      complexity V b ∧ complexity W b ∧ codimAtLeast V 2 ∧ codimAtLeast W 3 ∧
      ∀ (i : Fin 4) (u : Vec K 6),chartValue i u∈V ∧ (eval u (pencilCuts i)=0 → chartValue i u∈W) := by
  obtain ⟨b,size⟩ := parametrizedImage_complexity 6 0 8 10 3
  refine ⟨8+4*b,?_⟩
  intro K _ _
  let U := (Set.univ : Set (Vec K 6))
  let A (i : Fin 4) : Chart K 6 := ⟨[pencilCuts i],[]⟩
  let V i := parametrizedImage (a:=0) U (pencilMaps i)
  let W i := parametrizedImage (a:=0) (A i).carrier (pencilMaps i)
  have cU : complexity U 10 := by
    let D : Chart K 6 := ⟨[],[]⟩
    exact ⟨by decide,[D],by simp,by simp [D,Chart.bounded],by simp [D,U,Chart.carrier]⟩
  have cW (i : Fin 4) : complexity (A i).carrier 10 :=
    Chart.complexity_carrier (b:=3) (by simp [A,Chart.bounded,(pencilDegrees i).1])
  have dW (i : Fin 4) : dimAtMost (A i).carrier 5 :=
    dimAtMost_subset (fun z hz ↦ (by simpa [A,Chart.carrier] using hz : eval z (pencilCuts i)=0))
      (hypersurface_dimAtMost (d:=5) (pencilCut_ne i))
  have dv (i : Fin 4) : dimAtMost (V i) 6 := dimAtMost_of_affineDim_le _ (by
    simpa only [U,affineDim_univ,Nat.cast_zero,add_zero] using parametrizedImage_dimension (a:=0) U (pencilMaps i))
  have dw (i : Fin 4) : dimAtMost (W i) 5 := dimAtMost_of_affineDim_le _ (by
    apply (parametrizedImage_dimension (a:=0) (A i).carrier (pencilMaps i)).trans
    simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost (dW i))
  refine ⟨⋃ i,V i,⋃ i,W i,complexity_iUnion_fin V (fun i ↦ size K _ _ cU (pencilDegrees i).2),
    complexity_iUnion_fin W (fun i ↦ size K _ _ (cW i) (pencilDegrees i).2),
    Or.inr ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_iUnion_fin V dv)⟩,
    Or.inr ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_iUnion_fin W dw)⟩,?_⟩
  intro i u
  have val : (fun j ↦ eval (Fin.append u (0 : Vec K 0)) (pencilMaps i j))=chartValue i u :=
    congrArg (fun h j ↦ eval h (pencilMaps i j)) (funext fun j ↦ Fin.append_left u (0 : Vec K 0) j)
  exact ⟨Set.mem_iUnion.mpr ⟨i,u,Set.mem_univ _,0,val⟩,fun zero ↦
    Set.mem_iUnion.mpr ⟨i,u,by simpa [A,Chart.carrier] using zero,0,val⟩⟩

private theorem chartRead (u : Vec K 6) :
    chartValue 0 u=Fin.append ![u 0,u 1,u 2,u 3] (binarySegre ![u 0,u 2] ![u 4,u 5]) ∧
    chartValue 1 u=Fin.append ![u 0,u 1,u 2,u 3] (binarySegre ![u 4,u 5] ![u 0,u 1]) ∧
    chartValue 2 u=Fin.append ![0,0,u 0,u 1] ![u 2,u 3,u 4,u 5] ∧
    chartValue 3 u=Fin.append ![0,u 0,0,u 1] ![u 2,u 3,u 4,u 5] := by
  have append (p v : Vec K 4) :
      Fin.append p v=![p 0,p 1,p 2,p 3,v 0,v 1,v 2,v 3] := by
    funext j;fin_cases j <;> rfl
  simp only [append]
  repeat' apply And.intro
  all_goals funext j;fin_cases j <;> simp [pencilMaps,chartValue,binarySegre]

/-- In the original displacement and normal frequency frame, the full
determinant pencil costs two conditions. Outside the codimension-three
exceptional support its active binary factor and the new frequency factor
are independent, and the marked displacement coordinate is nonzero. -/
theorem ruledPencilSupports :
    ∃ b,∀ (K : Type) [Field K] [IsAlgClosed K] (M : NormalForms K 4 4)
      (S R : Vec K 4 ≃ₗ[K] Vec K 4),(∀ x,R (M.mapValue x)=ruledValues (S x)) →
      ∃ V W : Set (Vec K 8),complexity V b ∧ complexity W b ∧ codimAtLeast V 2 ∧ codimAtLeast W 3 ∧
      ∀ p v : Vec K 4,(∀ a c : K,segreOutputDet (a • R v+c • R (M.mapValue p))=0) →
        Fin.append p v∈V ∧ (Fin.append p v∉W →
          let q := S p
          q 0≠0 ∧ ((∃ Y : Vec K 2,R v=binarySegre ![q 0,q 2] Y ∧ q 0*Y 1-q 1*Y 0≠0) ∨
            ∃ X : Vec K 2,R v=binarySegre X ![q 0,q 1] ∧ q 0*X 1-q 2*X 0≠0)) := by
  obtain ⟨b,charts⟩ := pencilChartSupports
  refine ⟨8+b,?_⟩
  intro K _ _ M S R values
  obtain ⟨V,W,cV,cW,dV,dW,hit⟩ := charts K
  let L := splitEndpointCoordinates K 4 4
  let Q := (L.trans (S.prodCongr R)).trans L.symm
  have frame (p v : Vec K 4) : Q (Fin.append p v)=Fin.append (S p) (R v) := by
    change L.symm ((S.prodCongr R) (L (Fin.append p v)))=_
    rw [show L (Fin.append p v)=(p,v) from Prod.ext (funext (Fin.append_left p v)) (funext (Fin.append_right p v))]
    rfl
  refine ⟨Q ⁻¹' V,Q ⁻¹' W,complexity_linearPullback Q.toLinearMap cV,complexity_linearPullback Q.toLinearMap cW,
    codimAtLeast_surjectivePreimage Q.toLinearMap Q.surjective dV,codimAtLeast_surjectivePreimage Q.toLinearMap Q.surjective dW,?_⟩
  intro p v pencil
  let q := S p
  let h := R v
  let P := ![q 0,q 2]
  let Y := ![q 0,q 1]
  have coord₄ (w : Vec K 4) : ![w 0,w 1,w 2,w 3]=w := by funext i;fin_cases i <;> rfl
  have coord₂ (w : Vec K 2) : ![w 0,w 1]=w := by funext i;fin_cases i <;> rfl
  have freq : segreOutputDet h=0 := by simpa only [one_smul,zero_smul,add_zero] using pencil 1 0
  have pure : ruledValues q=binarySegre P Y := by
    funext i;fin_cases i <;> simp [ruledValues,binarySegre,P,Y,mul_comm]
  have add : segreOutputDet (h+binarySegre P Y)=0 := by
    simpa only [one_smul,values,show ruledValues (S p)=binarySegre P Y from pure] using pencil 1 1
  change Q (Fin.append p v)∈V ∧ (Q (Fin.append p v)∉W → _)
  rw [frame]
  change Fin.append q h∈V ∧ (Fin.append q h∉W → _)
  have zeroBase (a : q 0=0) (side : q 1=0 ∨ q 2=0) : Fin.append q h∈V ∧ Fin.append q h∈W := by
    rcases side with first|second
    · let u := ![q 2,q 3,h 0,h 1,h 2,h 3]
      have eq : chartValue 2 u=Fin.append q h := by
        rw [(chartRead u).2.2.1]
        apply congrArg₂ Fin.append
        · exact (by simpa only [a,first] using coord₄ q : ![0,0,q 2,q 3]=q)
        · exact coord₄ h
      exact eq ▸ ⟨(hit 2 u).1,(hit 2 u).2 (by simpa [pencilCuts,u,segreOutputDet] using freq)⟩
    · let u := ![q 1,q 3,h 0,h 1,h 2,h 3]
      have eq : chartValue 3 u=Fin.append q h := by
        rw [(chartRead u).2.2.2]
        apply congrArg₂ Fin.append
        · exact (by simpa only [a,second] using coord₄ q : ![0,q 1,0,q 3]=q)
        · exact coord₄ h
      exact eq ▸ ⟨(hit 3 u).1,(hit 3 u).2 (by simpa [pencilCuts,u,segreOutputDet] using freq)⟩
  by_cases pp : P=0
  · obtain ⟨l,r⟩ := zeroBase (congrFun pp 0) (Or.inr (congrFun pp 1))
    exact ⟨l,fun no ↦ (no r).elim⟩
  by_cases yy : Y=0
  · obtain ⟨l,r⟩ := zeroBase (congrFun yy 0) (Or.inl (congrFun yy 1))
    exact ⟨l,fun no ↦ (no r).elim⟩
  rcases segreOutputDet_ruling P Y pp yy h freq add with ⟨t,read⟩|⟨t,read⟩
  · let u := ![q 0,q 1,q 2,q 3,t 0,t 1]
    have eq : chartValue 0 u=Fin.append q h := by
      rw [(chartRead u).1,read]
      exact congrArg₂ Fin.append (coord₄ q) (congrArg (binarySegre P) (coord₂ t))
    refine ⟨eq ▸ (hit 0 u).1,fun outside ↦ ?_⟩
    have live : q 0*(q 0*t 1-q 1*t 0)≠0 := fun zero ↦ outside (eq ▸
      (hit 0 u).2 (by simpa [pencilCuts,u] using zero))
    exact ⟨(mul_ne_zero_iff.mp live).1,Or.inl ⟨t,read,(mul_ne_zero_iff.mp live).2⟩⟩
  · let u := ![q 0,q 1,q 2,q 3,t 0,t 1]
    have eq : chartValue 1 u=Fin.append q h := by
      rw [(chartRead u).2.1,read]
      exact congrArg₂ Fin.append (coord₄ q) (congrArg (fun t ↦ binarySegre t Y) (coord₂ t))
    refine ⟨eq ▸ (hit 1 u).1,fun outside ↦ ?_⟩
    have live : q 0*(q 0*t 1-q 2*t 0)≠0 := fun zero ↦ outside (eq ▸
      (hit 1 u).2 (by simpa [pencilCuts,u] using zero))
    exact ⟨(mul_ne_zero_iff.mp live).1,Or.inr ⟨t,read,(mul_ne_zero_iff.mp live).2⟩⟩

end DimensionGrowth.PlaneConicFour
