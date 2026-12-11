/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalPole
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalSpan
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalSpan
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointIncidenceFamily
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! For a nonzero residual cube, a constant level on any surface
component would extend to a polynomial identity on the chart plane.
Its restriction to the pole divisor contradicts the nonzero residue. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

omit [NeZero (2:k)] in
private theorem squareCentre_component_identity (M : NormalForms k 3 5)
    (model : ∀ x,M.mapValue x=ternarySquareCentreMap x) (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0)
    (μ δ : k) (nd : δ≠0) (C₀ : Set (Vec k (3+2)))
    (dim : affineDim (twoEndpointFiber M p (squareCentreFrequency p μ δ))=2)
    (top : topComponent (twoEndpointFiber M p (squareCentreFrequency p μ δ)) C₀ 2)
    (Q : Poly k 2)
    (level : ∀ s y, squareCentreChartOpen μ δ s y →
      Fin.append (squareCentreEndpointPoint p s y) ![squareCentreLeftScalar μ δ s y,
        squareCentreRightScalar μ δ s y] ∈ C₀ → eval ![s,y] Q=0) : Q=0 := by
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
  by_contra nz
  have sub : proj '' U ⊆ {v | eval v Q=0} := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨s,y,eq,op⟩ := chart z hz
    rw [eq,read]
    apply level s y op
    change graph s y∈C₀
    exact eq ▸ hz.2
  have small := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=1) nz))
  exact (by decide : ¬(2:WithBot ℕ∞)≤1) (high.trans small)

/-- In the five-output square-centre frame, no original coefficient
and normal frequency can make the phase constant on a surface component
of the nonproportional chart when the residual coefficient is nonzero. -/
theorem fiveTernary_exceptionalComponent_nonconstant (M : NormalForms k 3 5)
    (model : ∀ x,M.mapValue x=ternarySquareCentreMap x) (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0)
    (μ δ κ : k) (nd : δ≠0) (nk : κ≠0) (w : Vec k (5+3)) (C₀ : Set (Vec k (3+2)))
    (dim : affineDim (twoEndpointFiber M p (squareCentreFrequency p μ δ))=2)
    (top : topComponent (twoEndpointFiber M p (squareCentreFrequency p μ δ)) C₀ 2) :
    w ∉ constantPhaseFrequencies
      (fun u ↦ κ*(back u 0*(front (n:=2) u 2)^3 + back u 1*((front u+p) 2)^3))
      (fiveTernaryEndpointOutput M p) C₀ := by
  intro constant
  obtain ⟨x₀,hx₀⟩ : C₀.Nonempty := by
    by_contra! empty
    have prime := top.2.1
    rw [empty,vanishingIdeal_empty] at prime
    exact prime.ne_top rfl
  let c := front (m:=5) w
  let l := back (m:=5) w
  let m := dot c (ternarySquareCentreMap p)
  let L := squareCentreMixedCoefficient c p
  let d := dot l p-μ*m+δ*L
  let e := l 2-μ*L
  let v := κ*(back x₀ 0*(front (n:=2) x₀ 2)^3+back x₀ 1*((front x₀+p) 2)^3)+dot w (fiveTernaryEndpointOutput M p x₀)
  let Q : Poly k 2 := squareCentrePhaseNumerator (C (p 2)) (C μ) (C δ) (C κ) (C m) (C d) (C e) (X 0) (X 1)-
    C v*X 1*X 0*(X 0+1)
  have val (s y : k) : eval ![s,y] Q =
      squareCentrePhaseNumerator (p 2) μ δ κ m d e s y-v*y*s*(s+1) := by
    simp [Q,squareCentrePhaseNumerator]
  have zero : Q=0 := by
    apply squareCentre_component_identity M model p P μ δ nd C₀ dim top Q
    intro s y op mem
    let u := Fin.append (squareCentreEndpointPoint p s y)
      ![squareCentreLeftScalar μ δ s y,squareCentreRightScalar μ δ s y]
    have eq := constant u mem x₀ hx₀
    change κ*(_+_) + dot w (fiveTernaryEndpointOutput M p u)=v at eq
    rw [endpointOutput_pairing] at eq
    have fr : front u=squareCentreEndpointPoint p s y := funext (Fin.append_left _ _)
    have ba : back u=![squareCentreLeftScalar μ δ s y,squareCentreRightScalar μ δ s y] := funext (Fin.append_right _ _)
    rw [fr,ba,model] at eq
    have phase := fiveTernary_exceptionalPhase p c l μ δ κ s y op.1 op.2.1 op.2.2.1
    have pv : squareCentrePhase (p 2) μ δ κ m d e s y=v := by
      rw [←phase,add_comm]
      exact eq
    rw [squareCentrePhase_fraction _ _ _ _ _ _ _ _ _ op.1 op.2.1 op.2.2.1] at pv
    rw [val]
    linear_combination (div_eq_iff (mul_ne_zero (mul_ne_zero op.2.2.1 op.1) op.2.1)).mp pv
  have slope (y : k) (ny : y≠0) : μ*y-δ=0 := by
    have residue := (val 0 y).symm.trans (by rw [zero,map_zero])
    rw [squareCentrePhaseNumerator_zero] at residue
    simp only [mul_zero,zero_mul,zero_add,sub_zero] at residue
    exact (mul_eq_zero.mp ((mul_eq_zero.mp residue).resolve_left ny)).resolve_left (mul_ne_zero nk (pow_ne_zero 2 ny))
  have h₁ := slope 1 one_ne_zero
  have h₂ := slope (-1) (neg_ne_zero.mpr one_ne_zero)
  exact nd ((mul_eq_zero.mp (show (2:k)*δ=0 by linear_combination -h₁-h₂)).resolve_left (NeZero.ne _))

end DimensionGrowth
