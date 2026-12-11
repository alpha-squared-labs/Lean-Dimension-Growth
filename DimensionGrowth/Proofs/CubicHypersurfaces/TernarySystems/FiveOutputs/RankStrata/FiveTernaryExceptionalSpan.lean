/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalPhase
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointIncidenceFamily
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! On each two-dimensional component of the exceptional fibre, the
original coefficient image (r H(t+p),t) spans at least three affine
directions. The argument uses the full dimension of the two chart
parameters and works for arbitrary residual phase. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

omit [IsAlgClosed k] [NeZero (2:k)] in
private theorem squareCentre_getChart (M : NormalForms k 3 5)
    (model : ∀ x,M.mapValue x=ternarySquareCentreMap x) (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0)
    (μ δ : k) (nd : δ≠0) (z : Vec k (3+2)) (h : z∈twoEndpointFiber M p (squareCentreFrequency p μ δ)) :
    ∃ s y,z=Fin.append (squareCentreEndpointPoint p s y)
      ![squareCentreLeftScalar μ δ s y,squareCentreRightScalar μ δ s y] ∧ squareCentreChartOpen μ δ s y := by
  have eta : ![back (m:=3) z 0,back (m:=3) z 1]=back (m:=3) z := by funext i;fin_cases i <;> rfl
  have split : Fin.append (front z) ![back (m:=3) z 0,back (m:=3) z 1]=z :=
    (congrArg (Fin.append (front z)) eta).trans Fin.append_castAdd_natAdd
  obtain ⟨s,y,x,op,b,r⟩ := (fiveTernary_exceptionalChart M model p P μ δ nd _ _ _).mp (split ▸ h)
  exact ⟨s,y,split.symm.trans (by rw [x,b,r]),op⟩

/-- The original coefficient Fourier image on a double endpoint fibre. -/
def fiveTernaryEndpointOutput (M : NormalForms k 3 5) (p : Vec k 3) (z : Vec k (3+2)) : Vec k (5+3) :=
  Fin.append (back z 1 • M.mapValue (front z+p)) (front z)

private theorem fullPlanePhase (V : Set (Vec k 2)) (high : 2≤affineDim V) (δ M D E K : k)
    (nd : δ≠0) (identity : ∀ z∈V, δ*M*z 0*(z 0+1)+D*z 0*z 1+E*(z 1)^2-K*z 1=0) :
    M=0 ∧ D=0 ∧ E=0 := by
  let Q : Poly k 2 := C (δ*M)*X 0*(X 0+1)+C D*X 0*X 1+C E*X 1^2-C K*X 1
  have val (z : Vec k 2) : eval z Q=δ*M*z 0*(z 0+1)+D*z 0*z 1+E*(z 1)^2-K*z 1 := by simp [Q]
  have zero : Q=0 := by
    by_contra nz
    have sub : V⊆{z | eval z Q=0} := fun z h ↦ (val z).trans (identity z h)
    have small := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=1) nz))
    exact (by decide : ¬(2 : WithBot ℕ∞)≤1) (high.trans small)
  have law (s y : k) : δ*M*s*(s+1)+D*s*y+E*y^2-K*y=0 := by
    exact (val ![s,y]).symm.trans (by rw [zero,map_zero])
  have m : M=0 := by
    have e : δ*M*2=0 := by linear_combination law 1 0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (NeZero.ne _))).resolve_left nd
  have e : E=0 := by
    apply (mul_eq_zero.mp (show (2:k)*E=0 by linear_combination law 0 1+law 0 (-1))).resolve_left (NeZero.ne _)
  have d : D=0 := by linear_combination law 1 1-law 0 1-2*δ*m
  exact ⟨m,d,e⟩

private theorem endpointOutput_pairing (M : NormalForms k 3 5) (p : Vec k 3) (w : Vec k (5+3)) (z : Vec k (3+2)) :
    dot w (fiveTernaryEndpointOutput M p z)=back z 1*dot (front w) (M.mapValue (front z+p))+dot (back w) (front z) := by
  have split {m n : ℕ} (a : Vec k (m+n)) (u : Vec k m) (v : Vec k n) :
      dot a (Fin.append u v)=dot (front a) u+dot (back a) v := by
    simp [dot,Fin.sum_univ_add,front,back]
  rw [fiveTernaryEndpointOutput,split]
  change _ ⬝ᵥ (_ • _) + _ = _
  rw [dotProduct_smul,smul_eq_mul]
  rfl

/-- Every actual two-dimensional top component, including its closure
outside the chart, has at least three affine coefficient directions. -/
theorem fiveTernary_exceptionalComponent_span (M : NormalForms k 3 5)
    (model : ∀ x,M.mapValue x=ternarySquareCentreMap x) (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0)
    (μ δ : k) (nd : δ≠0) (C₀ : Set (Vec k (3+2)))
    (dim : affineDim (twoEndpointFiber M p (squareCentreFrequency p μ δ))=2)
    (top : topComponent (twoEndpointFiber M p (squareCentreFrequency p μ δ)) C₀ 2) :
    3≤finrank k (outputDirections (fiveTernaryEndpointOutput M p) C₀) := by
  let T := twoEndpointFiber M p (squareCentreFrequency p μ δ)
  let U := T∩C₀
  have dense := topIntersection_ideal (S:=T) (e:=2) dim top
  have udim : affineDim U=2 := by
    change ringKrullDim (Poly k (3+2) ⧸ vanishingIdeal k (T∩C₀))=_
    rw [dense];exact top.2.2.1
  obtain ⟨i,np,entry⟩ : ∃ i : Fin 3,p i≠0 ∧ ∀ s y,squareCentreEndpointPoint p s y i=s*p i := by
    rcases P with hx|hy
    · exact ⟨0,hx,fun _ _ ↦ rfl⟩
    · exact ⟨1,hy,fun _ _ ↦ rfl⟩
  let x (j : Fin 3) : Poly k (3+2) := X (j.castAdd 2)
  let sP := C (p i)⁻¹*x i
  let readpol : Fin 2 → Poly k (3+2) := ![sP,x 2-C (p 2)*sP]
  let proj (z : Vec k (3+2)) := fun j ↦ eval z (readpol j)
  let graph (s y : k) := Fin.append (squareCentreEndpointPoint p s y)
    ![squareCentreLeftScalar μ δ s y,squareCentreRightScalar μ δ s y]
  have chart (z) (h : z∈U) : ∃ s y,z=graph s y ∧ squareCentreChartOpen μ δ s y :=
    squareCentre_getChart M model p P μ δ nd z h.1
  have read (s y : k) : proj (graph s y)=![s,y] := by
    have coord (j) : eval (graph s y) (x j)=squareCentreEndpointPoint p s y j :=
      (eval_X _).trans (Fin.append_left _ _ j)
    have rs : eval (graph s y) sP=s := by
      simp only [sP,map_mul,eval_C,coord,entry]
      field_simp
    funext j;fin_cases j
    · exact rs
    · change eval (graph s y) (x 2-C (p 2)*sP)=y
      rw [map_sub,map_mul,eval_C,coord,rs]
      change y+p 2*s-p 2*s=y;ring
  have inj : Set.InjOn proj U := by
    rintro z hz z' hz' eq
    obtain ⟨s,y,rfl,_⟩ := chart z hz
    obtain ⟨s',y',rfl,_⟩ := chart z' hz'
    rw [read,read] at eq
    exact congrArg₂ graph (congrFun eq 0) (congrFun eq 1)
  obtain ⟨b,bounded⟩ := twoEndpointFamily_complexity 3 5
  have comp : complexity T b := by
    let v := squareCentreFrequency p μ δ
    have fapp {a b : ℕ} (u : Vec k a) (w : Vec k b) : front (Fin.append u w)=u := funext (Fin.append_left u w)
    have bapp {a b : ℕ} (u : Vec k a) (w : Vec k b) : back (Fin.append u w)=w := funext (Fin.append_right u w)
    have setEq : {z : Vec k (3+2) | Fin.append (Fin.append p v) z∈twoEndpointFamily M}=T := by
      ext z
      let u := Fin.append p v
      change back (Fin.append u z)∈twoEndpointFiber M (front (front (Fin.append u z))) (back (front (Fin.append u z))) ↔ _
      rw [bapp,fapp,show front u=p from fapp _ _,show back u=v from bapp _ _]
    exact setEq ▸ (bounded k M).fibre (Fin.append p v)
  obtain ⟨b',closed⟩ := zeroLocus_complexity (vanishingIdeal k C₀)
  have projection := constructible_fibre_dimension U ⟨_,comp.inter (top.1 ▸ closed)⟩ readpol (e:=0) fun v ↦
    dimAtMost_zero_of_finite (Set.Subsingleton.finite (fun a ha b hb ↦ inj ha.1 hb.1
      ((funext ha.2).trans (funext hb.2).symm)))
  have high : 2≤affineDim (proj '' U) := by simpa only [udim,Nat.cast_zero,add_zero] using projection
  let W := outputDirections (fiveTernaryEndpointOutput M p) C₀
  let L := squareCentrePhaseCoefficientMap p μ δ
  have nc : C₀.Nonempty := by
    by_contra! empty
    have prime := top.2.1
    rw [empty,vanishingIdeal_empty] at prime
    exact prime.ne_top rfl
  obtain ⟨z₀,h₀⟩ := nc
  have sub : coordinateAnnihilator W≤L.ker := by
    intro w hw
    let c := front (m:=5) w
    let l := back (m:=5) w
    let m := dot c (ternarySquareCentreMap p)
    let v := squareCentreMixedCoefficient c p
    let d := dot l p-μ*m+δ*v
    let e := l 2-μ*v
    let u := dot w (fiveTernaryEndpointOutput M p z₀)
    have lev (z) (hz : z∈U) : dot w (fiveTernaryEndpointOutput M p z)=u := by
      have a := (mem_coordinateAnnihilator W w).mp hw _ (Submodule.subset_span ⟨z,hz.2,z₀,h₀,rfl⟩)
      exact sub_eq_zero.mp ((dotProduct_sub ..).symm.trans a)
    have ident : ∀ z∈proj '' U,δ*m*z 0*(z 0+1)+d*z 0*z 1+e*(z 1)^2-(u+μ*m)*z 1=0 := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨s,y,eq,op⟩ := chart z hz
      have value := lev z hz
      rw [eq,read]
      rw [eq,endpointOutput_pairing] at value
      have frontG : front (graph s y)=squareCentreEndpointPoint p s y := funext (Fin.append_left _ _)
      have backG : back (graph s y) 1=squareCentreRightScalar μ δ s y := Fin.append_right _ _ 1
      rw [frontG,backG,model] at value
      have phase := fiveTernary_exceptionalPhase p c l μ δ 0 s y op.1 op.2.1 op.2.2.1
      have ph : δ*m*s*(s+1)/y+d*s+e*y-μ*m=u := by
        simpa only [squareCentrePhase,zero_mul,add_zero] using phase.symm.trans (by simpa only [zero_mul,add_zero] using value)
      change δ*m*s*(s+1)+d*s*y+e*y^2-(u+μ*m)*y=0
      field_simp [op.2.2.1] at ph
      linear_combination ph
    obtain ⟨a,b,c'⟩ := fullPlanePhase (proj '' U) high δ m d e (u+μ*m) nd ident
    change ![m,d,e]=0
    funext j;fin_cases j <;> assumption
  have total := coordinateAnnihilator_rank W
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (fiveTernary_exceptionalPhaseCoefficient_onto p P μ δ),finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have upper := Submodule.finrank_mono sub
  change 3≤finrank k W
  omega

end DimensionGrowth
