/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentre

/-! The exceptional two-dimensional endpoint fibre of `Claim.ternaryQuadricsOrRankOneSection` in the
square-centre normal form. The two scalar variables are recovered from
the two affine coordinates, over the given field. -/

@[expose] public noncomputable section
open Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- On the nonproportional ruling, the second slope is a₀μ+δ. -/
def squareCentreFrequency (p : Vec k 3) (μ δ : k) : Vec k 5 :=
  ![μ*p 0^2,μ*p 0*p 1,μ*p 1^2,(p 2*μ+δ)*p 0,(p 2*μ+δ)*p 1]

def squareCentreEndpointPoint (p : Vec k 3) (s y : k) : Vec k 3 :=
  ![s*p 0,s*p 1,y+p 2*s]

def squareCentreLeftScalar (μ δ s y : k) : k := (μ*y-(s+1)*δ)/(y*s)
def squareCentreRightScalar (μ δ s y : k) : k := (-μ*y+s*δ)/(y*(s+1))

/-- The six factors cutting out the endpoint chart in its affine plane. -/
def squareCentreChartOpen (μ δ s y : k) : Prop :=
  s≠0 ∧ s+1≠0 ∧ y≠0 ∧ μ*y-(s+1)*δ≠0 ∧ -μ*y+s*δ≠0 ∧ μ*y-(2*s+1)*δ≠0

private theorem squareCentre_scalar_sum (μ δ s y : k) (hs : s≠0) (ht : s+1≠0) (hy : y≠0) :
    squareCentreLeftScalar μ δ s y+squareCentreRightScalar μ δ s y=(μ*y-(2*s+1)*δ)/(y*s*(s+1)) := by
  unfold squareCentreLeftScalar squareCentreRightScalar
  field_simp
  ring

private theorem squareCentre_scalar_equations (μ δ s y : k) (hs : s≠0) (ht : s+1≠0) (hy : y≠0) :
    let b := squareCentreLeftScalar μ δ s y
    let r := squareCentreRightScalar μ δ s y
    b*s^2+r*(s+1)^2= -μ ∧ y*(b*s+r*(s+1))= -δ := by
  dsimp [squareCentreLeftScalar,squareCentreRightScalar]
  constructor <;> field_simp <;> ring

private theorem squareCentre_scalar_unique (μ δ s y b r : k) (hs : s≠0) (ht : s+1≠0) (hy : y≠0)
    (quad : b*s^2+r*(s+1)^2= -μ) (mixed : y*(b*s+r*(s+1))= -δ) :
    b=squareCentreLeftScalar μ δ s y ∧ r=squareCentreRightScalar μ δ s y := by
  constructor
  · apply (eq_div_iff (mul_ne_zero hy hs)).mpr
    linear_combination (s+1)*mixed-y*quad
  · apply (eq_div_iff (mul_ne_zero hy ht)).mpr
    linear_combination y*quad-s*mixed

private theorem squareCentre_column (σ b r a c d e μ : k) (nz : σ≠0) (sum : σ=b+r)
    (aa : b*a^2+r*(a+c)^2= -(μ*c^2))
    (ad : b*(a*d)+r*((a+c)*(d+e))= -(μ*c*e))
    (dd : b*d^2+r*(d+e)^2= -(μ*e^2)) : a*e=c*d := by
  have vanish : σ*(a*e-c*d)^2=0 := by
    rw [sum]
    linear_combination e^2*aa-2*c*e*ad+c^2*dd
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp vanish).resolve_left nz))

private theorem squareCentrePoint_equations (p : Vec k 3) (μ δ s y b r : k) (P : p 0≠0 ∨ p 1≠0) :
    b • ternarySquareCentreMap (squareCentreEndpointPoint p s y)+
      r • ternarySquareCentreMap (squareCentreEndpointPoint p s y+p)= -squareCentreFrequency p μ δ ↔
    b*s^2+r*(s+1)^2= -μ ∧ y*(b*s+r*(s+1))= -δ := by
  constructor
  · intro eq
    have pair (i : Fin 3) (nz : p i≠0)
        (a : b*(s*p i)^2+r*(s*p i+p i)^2= -(μ*p i^2))
        (m : b*((y+p 2*s)*(s*p i))+r*((y+p 2*s+p 2)*(s*p i+p i))= -((p 2*μ+δ)*p i)) :
        b*s^2+r*(s+1)^2= -μ ∧ y*(b*s+r*(s+1))= -δ := by
      have q : b*s^2+r*(s+1)^2= -μ := by
        apply mul_right_cancel₀ (pow_ne_zero 2 nz)
        linear_combination a
      refine ⟨q,mul_right_cancel₀ nz ?_⟩
      linear_combination m-p 2*p i*q
    rcases P with nx|ny
    · exact pair 0 nx (congrFun eq 0) (congrFun eq 3)
    · exact pair 1 ny (congrFun eq 2) (congrFun eq 4)
  · rintro ⟨q,m⟩
    funext i
    fin_cases i <;> simp [ternarySquareCentreMap,squareCentreEndpointPoint,squareCentreFrequency]
    · linear_combination (p 0)^2*q
    · linear_combination p 0*p 1*q
    · linear_combination (p 1)^2*q
    · linear_combination p 0*m+p 2*p 0*q
    · linear_combination p 1*m+p 2*p 1*q

private theorem squareCentrePoint_nonzero (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0) (s y : k) :
    ternarySquareCentreMap (squareCentreEndpointPoint p s y)≠0 ↔ s≠0 := by
  constructor
  · intro nz zero
    apply nz
    subst s
    funext i; fin_cases i <;> simp [ternarySquareCentreMap,squareCentreEndpointPoint]
  · intro ns zero
    rcases P with nx|ny
    · exact (pow_ne_zero 2 (mul_ne_zero ns nx)) (congrFun zero 0)
    · exact (pow_ne_zero 2 (mul_ne_zero ns ny)) (congrFun zero 2)

theorem squareCentreEndpointPoint_add (p : Vec k 3) (s y : k) :
    squareCentreEndpointPoint p s y+p=squareCentreEndpointPoint p (s+1) y := by
  funext i;fin_cases i <;> simp [squareCentreEndpointPoint] <;> ring

/-- The entire original double endpoint fibre on the three-condition
stratum, including both nonzero endpoint masks and b+r≠0. -/
theorem fiveTernary_exceptionalChart (M : NormalForms k 3 5)
    (model : ∀ x,M.mapValue x=ternarySquareCentreMap x) (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0)
    (μ δ : k) (nd : δ≠0) (x : Vec k 3) (b r : k) :
    Fin.append x ![b,r]∈twoEndpointFiber M p (squareCentreFrequency p μ δ) ↔
      ∃ s y, x=squareCentreEndpointPoint p s y ∧ squareCentreChartOpen μ δ s y ∧
        b=squareCentreLeftScalar μ δ s y ∧ r=squareCentreRightScalar μ δ s y := by
  have fr : front (Fin.append x ![b,r])=x := funext (Fin.append_left x ![b,r])
  have ba : back (Fin.append x ![b,r])=![b,r] := funext (Fin.append_right x ![b,r])
  change (back _ 0*back _ 1*(back _ 0+back _ 1)≠0 ∧ M.mapValue (front _)≠0 ∧
    M.mapValue (front _+p)≠0 ∧ back _ 0 • M.mapValue (front _)+back _ 1 • M.mapValue (front _+p)=_) ↔ _
  simp only [fr,ba,model,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨br,first,second,eq⟩
    have nz := mul_ne_zero_iff.mp br
    have aligned := squareCentre_column (b+r) b r (x 0) (p 0) (x 1) (p 1) μ nz.2 rfl
      (congrFun eq 0) (congrFun eq 1) (congrFun eq 2)
    have param : ∃ s,x 0=s*p 0 ∧ x 1=s*p 1 := by
      rcases P with nx|ny
      · refine ⟨x 0/p 0,(div_mul_cancel₀ _ nx).symm,?_⟩
        field_simp;linear_combination -aligned
      · refine ⟨x 1/p 1,?_,(div_mul_cancel₀ _ ny).symm⟩
        field_simp;linear_combination aligned
    obtain ⟨s,hx,hy⟩ := param
    let y := x 2-p 2*s
    have point : x=squareCentreEndpointPoint p s y := by
      funext j;fin_cases j
      · exact hx
      · exact hy
      · change x 2=x 2-p 2*s+p 2*s;ring
    rw [point] at eq first second
    rw [squareCentreEndpointPoint_add] at second
    have ns := (squareCentrePoint_nonzero p P s y).mp first
    have nt := (squareCentrePoint_nonzero p P (s+1) y).mp second
    obtain ⟨q,m⟩ := (squareCentrePoint_equations p μ δ s y b r P).mp eq
    have ny : y≠0 := fun zero ↦ nd (by simpa [zero] using m.symm)
    obtain ⟨left,right⟩ := squareCentre_scalar_unique μ δ s y b r ns nt ny q m
    have nb := (mul_ne_zero_iff.mp nz.1).1
    have nr := (mul_ne_zero_iff.mp nz.1).2
    have nsu := nz.2
    rw [left,right,squareCentre_scalar_sum μ δ s y ns nt ny] at nsu
    exact ⟨s,y,point,⟨ns,nt,ny,(div_ne_zero_iff.mp (left ▸ nb)).1,
      (div_ne_zero_iff.mp (right ▸ nr)).1,(div_ne_zero_iff.mp nsu).1⟩,left,right⟩
  · rintro ⟨s,y,rfl,⟨ns,nt,ny,nb,nr,nsu⟩,rfl,rfl⟩
    refine ⟨mul_ne_zero (mul_ne_zero (div_ne_zero nb (mul_ne_zero ny ns)) (div_ne_zero nr (mul_ne_zero ny nt))) ?_,
      (squareCentrePoint_nonzero p P s y).mpr ns,?_,
      (squareCentrePoint_equations p μ δ s y _ _ P).mpr (squareCentre_scalar_equations μ δ s y ns nt ny)⟩
    · rw [squareCentre_scalar_sum μ δ s y ns nt ny]
      exact div_ne_zero nsu (mul_ne_zero (mul_ne_zero ny ns) nt)
    · rw [squareCentreEndpointPoint_add]
      exact (squareCentrePoint_nonzero p P (s+1) y).mpr nt

end DimensionGrowth
