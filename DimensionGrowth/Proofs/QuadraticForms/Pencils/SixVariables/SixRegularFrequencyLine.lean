/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The exceptional frequency line at a regular centre in the six-variable regular-pencil count.
The input E is the proper closed support at dilation one. Only the
original frequency and displacement enter the resulting codimension. -/
@[expose] public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k]

/-- An infinite set of scales on a given frequency line determines its
value at zero, including a constant frequency line. -/
theorem frequencyLine_at_zero {n : ℕ} {E : Set (Vec k n)} (closed : algebraicSet E)
    (w D : Vec k n) {U : Set k} (dense : U.Infinite) (inside : ∀ u∈U,w+u • D∈E) : w∈E := by
  rw [←closed]
  intro f hf
  let coords (i : Fin n) := Polynomial.C (w i)+Polynomial.X*Polynomial.C (D i)
  let g := eval₂Hom Polynomial.C coords f
  have value (u : k) : g.eval u=eval (w+u • D) f := by
    change Polynomial.evalRingHom u (eval₂Hom Polynomial.C coords f)=_
    rw [map_eval₂Hom]
    have coeff : (Polynomial.evalRingHom u).comp Polynomial.C=RingHom.id k := by ext; simp
    rw [coeff]
    apply congrArg (fun z : Vec k n ↦ eval₂Hom (RingHom.id k) z f)
    funext i
    simp [coords]
    exact mul_comm ..
  have gone : g=0 := g.eq_zero_of_infinite_isRoot (dense.mono fun u hu ↦
    (value u).trans ((mem_vanishingIdeal_iff.mp hf) _ (inside u hu)))
  simpa [gone] using (value 0).symm

def regularFrequencySupport (F : Poly k 8) (E : Set (Vec k 8)) : Set (Vec k 16) :=
  {z | let h := front (m:=8) (n:=8) z; let w := back (m:=8) (n:=8) z
       w=0 ∨ (w∈E ∧ w≠0 ∧ eval h F=0 ∧ dot w h=0)}

theorem denseScales_mem_regularFrequencySupport [NeZero (2:k)] (F : Poly k 8) {E : Set (Vec k 8)}
    (closed : algebraicSet E) (h w : Vec k 8) {U : Set k} (dense : U.Infinite)
    (flat : ∀ u∈U,2*u*eval h F+dot w h=0 ∧ w+u • gradientAt F h∈E) :
    Fin.append h w ∈ regularFrequencySupport F E := by
  have fst : front (m:=8) (n:=8) (Fin.append h w)=h := funext (Fin.append_left h w)
  have snd : back (m:=8) (n:=8) (Fin.append h w)=w := funext fun i ↦ Fin.append_right ..
  simp only [regularFrequencySupport,Set.mem_ofPred_eq,fst,snd]
  by_cases zero : w=0
  · exact Or.inl zero
  let g := Polynomial.C (2*eval h F)*Polynomial.X + Polynomial.C (dot w h)
  have vanish : g=0 := g.eq_zero_of_infinite_isRoot (dense.mono fun u hu ↦ by
    change g.eval u=0
    simpa [g,mul_right_comm] using (flat u hu).1)
  have pair := congrArg (Polynomial.eval 0) vanish
  have one := congrArg (Polynomial.eval 1) vanish
  simp only [g,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_zero,mul_zero,zero_add,mul_one] at pair one
  exact Or.inr ⟨frequencyLine_at_zero closed _ _ dense (fun u hu ↦ (flat u hu).2),zero,
    (mul_eq_zero.mp (by simpa [pair] using one : (2:k)*eval h F=0)).resolve_left (NeZero.ne _),pair⟩

/-- Uniform geometric support of the (9/2,3) row. Away from zero frequency
the original displacement lies on a proper hyperplane section of the
integral cubic. The full zero-frequency axis has dimension eight. -/
theorem regularFrequencySupport_bounds (b : ℕ) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k 8), F.IsHomogeneous 3 → Irreducible F →
      ∀ (E : Set (Vec k 8)),algebraicSet E → E≠Set.univ → complexity E b →
      complexity (regularFrequencySupport F E) B ∧ codimAtLeast (regularFrequencySupport F E) 3 := by
  obtain ⟨a,compl⟩ := constructibleComplement_bound 16 34
  let s := 16+b
  let t := s+a+s*a
  refine ⟨34+(t+20+t*20),?_⟩
  intro k _ _ F hom irr E closed proper ce
  let H : Vec k 16 →ₗ[k] Vec k 8 := LinearMap.funLeft k k (Fin.castAdd 8)
  let W : Vec k 16 →ₗ[k] Vec k 8 := LinearMap.funLeft k k (Fin.natAdd 8)
  let J : Poly k 16 := ∑ i : Fin 8, X (i.natAdd 8)*X (i.castAdd 8)
  let U : Chart k 16 := ⟨[linearPullback H F,J],[]⟩
  let Z := (W ⁻¹' E ∩ (W.ker : Set _)ᶜ) ∩ U.carrier
  have pairing (z) : eval z J=dot (W z) (H z) := by simp [J,H,W,dot]
  have dc : (linearPullback H F).totalDegree≤3 := (linearPullback_totalDegree_le H F).trans hom.totalDegree_le
  have dj : J.totalDegree≤3 := (totalDegree_finsetSum ..).trans (Finset.sup_le fun i _ ↦
    ((isHomogeneous_X k (i.natAdd 8)).mul (isHomogeneous_X k (i.castAdd 8))).totalDegree_le.trans (by decide))
  have bounded : U.bounded 3 := by simp [U,Chart.bounded,dc,dj]
  have axis := quadricZeroCentre_linearSpace_complexity W.ker
  have cz : complexity Z (t+20+t*20) := ((complexity_linearPullback W ce).inter
    (compl k _ axis)).inter (Chart.complexity_carrier bounded)
  have uc (z) : z∈U.carrier ↔ eval (H z) F=0 ∧ dot (W z) (H z)=0 := by
    simp [U,Chart.carrier,eval_linearPullback,pairing]
  have pieces : regularFrequencySupport F E=(W.ker:Set _) ∪ Z := by
    ext z
    change (W z=0 ∨ W z∈E ∧ W z≠0 ∧ eval (H z) F=0 ∧ dot (W z) (H z)=0) ↔
       W z=0 ∨ (W z∈E ∧ W z≠0) ∧ z∈U.carrier
    rw [uc]; tauto
  rw [pieces]
  refine ⟨complexity_union_add axis cz,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=13) (dimAtMost_union ?_ ?_)⟩⟩
  · have onto : Function.Surjective W := fun w ↦ ⟨Fin.append (0:Vec k 8) w,funext fun i ↦ Fin.append_right ..⟩
    have rank := W.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
    exact Or.inr ⟨_,subspace_affineDim W.ker,by exact_mod_cast (show finrank k W.ker≤13 by omega)⟩
  have eqn : ∃ g∈vanishingIdeal k E,g≠0 := by
    by_contra! none
    apply proper
    rw [←closed]
    ext x
    simp only [Set.mem_univ,iff_true]
    intro g hg
    simp [none g hg]
  obtain ⟨g,vg,ng⟩ := eqn
  have base : dimAtMost E (7:ℕ) := dimAtMost_subset (fun x (hx : x∈E) ↦ mem_vanishingIdeal_iff.mp vg x hx) (hypersurface_dimAtMost (d:=7) ng)
  apply incidence_dimension_over_tail Z ⟨_,cz⟩ E base (fun z (m : z∈Z) ↦ m.1.1) (e:=6)
  intro w
  let Y := {h : Vec k 8 | Fin.append h w∈Z}
  rcases Set.eq_empty_or_nonempty Y with empty | present
  · exact Or.inl empty
  have first (h : Vec k 8) : H (Fin.append h w)=h := funext (Fin.append_left h w)
  have second (h : Vec k 8) : W (Fin.append h w)=w := funext fun i ↦ Fin.append_right ..
  have nw : w≠0 := by
    obtain ⟨h,m⟩ := present
    exact fun zero ↦ m.1.2 ((second h).trans zero)
  have evalL (h) : eval h (linForm w)=dot w h := by simp [linForm,dot]
  have nz : linForm w≠0 := by
    intro h
    apply nw
    funext i
    have v := evalL (Pi.single i 1)
    rw [h,map_zero] at v
    exact (dotProduct_single_one ..).symm.trans v.symm
  have lin : (linForm w).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ _
  have cop : ¬F∣linForm w := by
    intro dvd
    have low := (totalDegree_le_of_dvd_of_isDomain dvd nz).trans lin.totalDegree_le
    rw [hom.totalDegree irr.ne_zero] at low
    omega
  have cut (h) (m : h∈Y) : eval h F=0 ∧ eval h (linForm w)=0 := by
    simpa only [first,second,evalL] using (uc _).mp m.2
  obtain ⟨e,dim,le⟩ := properIntersection_dimension F (linForm w) irr cop Y present
    (fun h m ↦ (cut h m).1) (fun h m ↦ (cut h m).2)
  exact Or.inr ⟨e,dim,by exact_mod_cast (show e≤6 by omega)⟩

/-- Outside the codimension-three support the number of exceptional
geometric scales is uniformly bounded by the complexity of the frequency
support at dilation one. This includes all exceptional rational scales. -/
theorem exceptionalFrequencyScales_count (b : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (k : Type) [Field k] [IsAlgClosed k] [NeZero (2:k)] (F : Poly k 8)
      (E : Set (Vec k 8)),algebraicSet E → complexity E b → ∀ (h w : Vec k 8),
      Fin.append h w∉regularFrequencySupport F E →
      CardBound {u : k | 2*u*eval h F+dot w h=0 ∧ w+u • gradientAt F h∈E} C := by
  let a := 2+b
  obtain ⟨C,one,count⟩ := finiteConstructible_card (a+3+a*3) 1
  refine ⟨C,one,?_⟩
  intro k _ _ _ F E closed ce h w away
  let U := {u : k | 2*u*eval h F+dot w h=0 ∧ w+u • gradientAt F h∈E}
  have finite : U.Finite := by
    by_contra infinite
    exact away (denseScales_mem_regularFrequencySupport F closed h w infinite (fun _ hu ↦ hu))
  let D := gradientAt F h
  let L : Vec k (1+1) →ₗ[k] Vec k 8 :=
    (LinearMap.proj (R:=k) 0).smulRight w + (LinearMap.proj (R:=k) 1).smulRight D
  let e := Equiv.funUnique (Fin 1) k
  let unit : Vec k 1 := fun _ ↦ 1
  have read (x : Vec k 1) : L (Fin.append unit x)=w+(e x) • D := by
    change Fin.append unit x 0 • w + Fin.append unit x 1 • D=w+x 0 • D
    rw [show Fin.append unit x 0=1 from Fin.append_left unit x 0,
      show Fin.append unit x 1=x 0 from Fin.append_right unit x 0,one_smul]
  let A : Poly k 1 := MvPolynomial.C (2*eval h F)*X 0 + MvPolynomial.C (dot w h)
  let V : Chart k 1 := ⟨[A],[]⟩
  have deg : A.totalDegree≤1 := (totalDegree_add ..).trans
    (max_le (isHomogeneous_C_mul_X _ _).totalDegree_le (by simp))
  have small : V.bounded 1 := by simp [V,Chart.bounded,deg]
  have eq : e ⁻¹' U={x : Vec k 1 | Fin.append unit x ∈ L ⁻¹' E} ∩ V.carrier := by
    ext x
    change (2*e x*eval h F+dot w h=0 ∧ w+e x • D∈E) ↔ L (Fin.append unit x)∈E ∧ x∈V.carrier
    rw [read]
    simp [V,A,Chart.carrier,e,mul_right_comm,and_comm,Equiv.funUnique]
  have bound := count k (e ⁻¹' U) (eq ▸
    ((complexity_linearPullback L ce).fibre (m:=1) unit).inter (Chart.complexity_carrier small))
    (finite.preimage e.injective.injOn)
  have cap := bound.2
  rw [Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])] at cap
  exact ⟨finite,cap⟩

end DimensionGrowth.SixRegular
