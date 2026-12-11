/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveSingleTransform
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.PairedEndpointReducedFibre
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The regular-centre part of the actual nonopposite endpoint incidence.
Both the endpoint frame and the marked conic may be geometric. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- At fixed nonopposite scalars $b,r$ the first coordinate of the
translated centre detects the finite fibres of the four mixed outputs. -/
@[expose] def planeConicFiveRegularCentre {k : Type} [Field k] {n : ℕ} (E : Endpoint k n 5 4)
    (h l : Vec k n) : Set (Vec (Alg k) (4+2)) :=
  {z ∈ (E.reduced h l true).domain 0 | let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
    ((back z 0+back z 1) • front z+back z 1 • p) 0≠0}

/-- Over any field the marked output level contains at most two points. -/
theorem planeConicFive_openFibre_card {k : Type} [Field k] (A : Mat k 3) (w : Vec k 5) :
    {x : Vec k 4 | x 0≠0 ∧ planeConicFiveValues A x=w}.ncard≤2 := by
  classical
  let S := {x : Vec k 4 | x 0≠0 ∧ planeConicFiveValues A x=w}
  rcases S.eq_empty_or_nonempty with empty|⟨y,hy⟩
  · simp [show {x : Vec k 4 | x 0≠0 ∧ planeConicFiveValues A x=w}=∅ from empty]
  have sub : S⊆({y,-y} : Set (Vec k 4)) := fun x hx ↦ by
    simpa using planeConicFive_openFibre_eq_or_neg A hx.1 (hx.2.trans hy.2.symm)
  apply (Set.ncard_le_ncard sub).trans
  by_cases eq : y= -y
  · rw [←eq];simp
  · exact (Set.ncard_pair eq).le

/-- Each scalar fibre of the actual reduced incidence has at most two
normal points when its translated centre has first coordinate nonzero. -/
theorem planeConicFive_nonoppositeScalarFibre {k : Type} [Field k] {n : ℕ} (E : Endpoint k n 5 4)
    (A : Mat (Alg k) 3) (out : ∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x)
    (h l : Vec k n) (a : Vec (Alg k) 2) :
    let S := {x | Fin.append x a∈planeConicFiveRegularCentre E h l}
    S.Finite ∧ S.ncard≤2 := by
  classical
  intro S
  let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
  let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
  let b := a 0
  let r := a 1
  let d := b+r
  let u := r/d
  let w := -(d⁻¹ • v)-(u*(1-u)) • planeConicFiveValues A p
  let f := fun x : Vec (Alg k) 4 ↦ x+u • p
  have head (x : Vec (Alg k) 4) : front (Fin.append x a)=x := funext (Fin.append_left x a)
  have tail (x : Vec (Alg k) 4) : back (Fin.append x a)=a := funext (Fin.append_right x a)
  have into : Set.MapsTo f S {t | t 0≠0 ∧ planeConicFiveValues A t=w} := by
    intro x hx
    obtain ⟨mem,on⟩ := hx
    obtain ⟨sc,_,_,eq⟩ := (pairedEndpoint_reduced_mem E h l _).mp mem
    rw [head,tail] at eq
    rw [tail] at sc
    have nz : d≠0 := sc.2.2
    have times : d*u=r := by dsimp only [u];field_simp
    have centre : d • f x=d • x+r • p := by rw [show f x=x+u • p from rfl,smul_add,smul_smul,times]
    change ((back (Fin.append x a) 0+back (Fin.append x a) 1) • front (Fin.append x a)+back (Fin.append x a) 1 • p) 0≠0 at on
    rw [tail,head] at on
    constructor
    · intro zero
      apply on
      change (d • x+r • p) 0=0
      rw [←centre,Pi.smul_apply,zero,smul_zero]
    · rw [←out]
      funext i
      have rel : b*eval x (E.H i)+r*eval (x+p) (E.H i)+v i=0 := congrFun eq i
      change eval (x+u • p) (E.H i)= -(d⁻¹*(v i))-u*(1-u)*planeConicFiveValues A p i
      rw [quadratic_endpoint_interpolation (E.quad i),←out]
      apply sub_left_inj.mpr
      have first : d*(1-u)=b := by rw [mul_sub,mul_one,times];dsimp [d];ring
      apply mul_left_cancel₀ nz
      rw [mul_add,←mul_assoc,←mul_assoc,first,times,mul_neg,←mul_assoc,mul_inv_cancel₀ nz,one_mul]
      linear_combination rel
  have inj : Function.Injective f := fun _ _ eq ↦ add_right_cancel eq
  have finite := planeConicFive_openFibre_finite A w
  exact ⟨Set.Finite.of_injOn into inj.injOn finite,
    (Set.ncard_le_ncard_of_injOn f into inj.injOn finite).trans (planeConicFive_openFibre_card A w)⟩

/-- A bound on the original mask gives a uniform complexity bound for
the regular-centre sub-open in the actual reduced scalar coordinates. -/
theorem planeConicFive_regularCentreComplexity (n b : ℕ) : ∃ c,∀ (k : Type) [Field k]
    (E : Endpoint k n 5 4),complexity E.openSet b → ∀ h l,complexity (planeConicFiveRegularCentre E h l) c := by
  obtain ⟨a,base⟩ := Endpoint.reduced_bounded n 5 4 b
  refine ⟨a+9+a*9,?_⟩
  intro k _ E size h l
  let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
  let u : Poly (Alg k) (4+2) := X ((0 : Fin 2).natAdd 4)
  let r : Poly (Alg k) (4+2) := X ((1 : Fin 2).natAdd 4)
  let T : Chart (Alg k) (4+2) := ⟨[],[(u+r)*X ((0:Fin 4).castAdd 2)+r*C (p 0)]⟩
  have eq : planeConicFiveRegularCentre E h l=(E.reduced h l true).domain 0 ∩ T.carrier := by
    ext x
    simp [planeConicFiveRegularCentre,T,u,r,p,Chart.carrier,front,back,smul_eq_mul]
  have bound : T.bounded 2 := by
    refine ⟨by simp [T],?_⟩
    intro P hP
    obtain rfl : P=(u+r)*X ((0:Fin 4).castAdd 2)+r*C (p 0) := by simpa [T] using hP
    apply (totalDegree_add ..).trans (max_le _ _)
    · exact (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_add u r).trans
        (max_le (totalDegree_X ..).le (totalDegree_X ..).le)) (totalDegree_X ..).le)
    · apply (totalDegree_mul ..).trans
      simp [r]
  exact eq ▸ (Phase.nullaryDomain_complexity (base k E h l true size)).inter (Chart.complexity_carrier bound)

/-- With the two original endpoint masks, the regular-centre incidence
has dimension at most two, uniformly for every displacement and frequency. -/
theorem planeConicFive_nonoppositeRegularDimension {k : Type} [Field k] {n b : ℕ}
    (E : Endpoint k n 5 4) (A : Mat (Alg k) 3) (out : ∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x)
    (size : complexity E.openSet b) (h l : Vec k n) : dimAtMost (planeConicFiveRegularCentre E h l) 2 := by
  obtain ⟨c,bounded⟩ := planeConicFive_regularCentreComplexity n b
  apply incidence_dimension_over_tail (d:=2) (e:=0) _ ⟨c,bounded k E size h l⟩ Set.univ
    (Or.inr ⟨2,affineDim_univ 2,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  exact fun a ↦ dimAtMost_zero_of_finite (planeConicFive_nonoppositeScalarFibre E A out h l a).1

end DimensionGrowth
