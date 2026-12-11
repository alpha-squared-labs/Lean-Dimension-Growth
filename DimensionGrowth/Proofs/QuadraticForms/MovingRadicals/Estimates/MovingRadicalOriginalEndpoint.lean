/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOriginalSingle
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalResidueGeometry
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! The original finite-field endpoint, its principal block and the
single Fourier estimate on each refinement of the chosen endpoint. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil RegularRadical MovingEightPair
variable {k : Type} [Field k] [Fintype k] {n N r f : ℕ}

@[expose] def originalEndpointData (G : Poly k n) (N r f : ℕ) : Prop :=
  ∃ (P : Pencil k N) (F : Poly k (N+2)) (L : Vec k n →ₗ[k] Vec k (N+2))
      (J : Vec k (N+2) →ₗ[k] Vec k n) (I : Fin r ↪ Fin N) (d : ℕ) (D : Poly k 2),
    (∀ y,L (J y)=y) ∧ G=linearPullback L F ∧ finrank k P.commonRadical=f ∧
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) ∧
    (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) ∧
    (∀ t : Vec (Alg k) 2,(geometricMember P t).rank≤r) ∧
    r≤d ∧ d≤r+2 ∧ D.IsHomogeneous d ∧ D≠0 ∧
    (∀ t,eval t D≠0 → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) ∧
    (0<f → ∃ a∈P.commonRadical,∀ t,eval t D≠0 → eval t (radicalOutput P a)≠0) ∧
    ∀ (d' : ℕ) (E : Poly k 2),0<d' → E.IsHomogeneous d' → E≠0 →
      (∀ t,eval t E≠0 → eval t D≠0) →
      ∃ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)),
        admissibleOpen H O (n+(2+d'+1)) ∧
        {x | geomGrid O x}=L ⁻¹' endpoint {t | eval t E≠0} ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ l : Vec k n,
          let T := singleFT ψ (centered G {x | geomGrid O x}) l
          (¬ (∀ a∈L.ker,dot l a=0) → T=0) ∧
          ‖T‖≤residueSize k^((n-(N+2):ℕ)+((N:ℝ)+(if 0<f then 1 else 2)-r/2))

theorem originalEndpoint_of_presentation (wide : 7≤N) (char : N<ringChar k)
    (G : Poly k n) (geo : geoForm 3 G) (eff : effective G=N+2)
    (present : MovingRadical.residuePresentation N r f G) : originalEndpointData G N r f := by
  obtain ⟨P,F,L,J,dim,model,split,eq,peak,floor,upper⟩ := present
  let ι := algebraMap k (Alg k)
  have nz (j : ℕ) (pos : 0<j) (small : j<ringChar k) : (j:k)≠0 :=
    fun z ↦ small.not_ge (Nat.le_of_dvd pos ((ringChar.spec k j).mp z))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by omega)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by omega)⟩
  have rank (t : Vec k 2) : (P.matrix t).rank≤r := by
    have e : geometricMember P (extendVec ι t)=(P.matrix t).map ι := by
      ext i j
      change ι (t 0)*ι (P.M₀ i j)+ι (t 1)*ι (P.M₁ i j)=ι (t 0*P.M₀ i j+t 1*P.M₁ i j)
      rw [map_add,map_mul,map_mul]
    simpa only [e,matrixRank_map] using upper (extendVec ι t)
  let e := splitEndpointCoordinates k N 2
  let C := e.toLinearMap.comp L
  have onto : Function.Surjective C := e.surjective.comp (fun y ↦ ⟨J y,split y⟩)
  have ground : P.hasModel G := ⟨C,onto,fun x ↦ by
    have v := model (C x).1 (C x).2
    change eval (e.symm (e (L x))) F=_ at v
    rw [e.symm_apply_apply] at v
    exact (eq ▸ eval_linearPullback L x F).trans v⟩
  obtain ⟨s,ns,rs⟩ := peak
  have outputs := P.commonRadical_output_ne_zero_of_translations (fun h ↦ vertex_of_cubic_translations geo.1 h) eff ground
  obtain ⟨I,d,D,lower,higher,hom,nonzero,chart,common⟩ := endpointDivisor P ⟨s,rs⟩ rank outputs
  have live := dim ▸ common
  refine ⟨P,F,L,J,I,d,D,split,eq,dim,model,floor,upper,lower,higher,hom,nonzero,chart,live,?_⟩
  intro u E pos homE nzE inside
  obtain ⟨H,admissible⟩ := polynomialOpen pos E homE nzE
  let normal := (LinearMap.snd k (Vec k N) (Vec k 2)).comp C
  let B := geometricMap normal
  have sur : Function.Surjective normal := Prod.snd_surjective.comp onto
  let O := B ⁻¹' {v | eval v (geometric E)≠0}
  have grid : {x | geomGrid O x}=L ⁻¹' endpoint {t | eval t E≠0} := by
    ext x
    change eval (B (extendVec ι x)) (geometric E)≠0 ↔ eval (back (L x)) E≠0
    rw [geometricQuotient_extendVec]
    change eval (ι ∘ normal x) (map ι E)≠0 ↔ eval (normal x) E≠0
    rw [←MvPolynomial.map_eval,map_ne_zero_iff _ ι.injective]
  refine ⟨H.comap B,O,admissibleOpen_quotientPreimage normal admissible (geometricQuotient_surjective normal sur),grid,?_⟩
  intro ψ nt l
  rw [grid,eq]
  let active : Bool := decide (0<f)
  have witness (ha : active=true) (t : Vec k 2) (ht : eval t E≠0) :
      ∃ a,(P.matrix t) *ᵥ a=0 ∧ dot (fun i ↦ eval t (P.b i)) a≠0 := by
    obtain ⟨a,rad,out⟩ := live (of_decide_eq_true ha)
    exact ⟨a,(show P.commonRadical≤(P.matrix t).mulVecLin.ker from iInf_le _ t) rad,
      RegularRadical.output_eval P a t ▸ out t (inside t ht)⟩
  simpa only [active,decide_eq_true_eq] using singleTransform_pullback P {t | eval t E≠0}
    active (fun t ht ↦ (chart t (inside t ht)).1) witness F model L J split ψ nt (by omega) l

/-- Simultaneous original-field endpoint data for every good prime of the
original number-field equation. All constants precede the cubic. -/
theorem endpointCertificate (K : Type) [Field K] [NumberField K] (n N : ℕ) (wide : 7≤N) :
    ∃ d : ℕ,∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → pencilCase g N (fun P ↦ ¬P.regularModRadical) →
      ∃ (r f : ℕ) (z : 𝓞 K),4≤r ∧ r+f<N ∧ f≤3 ∧ (f=0 → 5≤r ∧ N+8≤3*r) ∧
        (0<f → N+2≤3*r) ∧ z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^d ∧
        ∀ (k : Type) [Field k] [Fintype k] (ρ : 𝓞 K →+* k),N<ringChar k → ρ z≠0 →
          let G := map ρ F
          geoForm 3 G ∧ effective G=N+2 ∧ originalEndpointData G N r f := by
  obtain ⟨d,cert⟩ := MovingRadical.residuePresentationCertificate K n N wide
  refine ⟨d,?_⟩
  intro F T big width g geo branch
  obtain ⟨r,f,z,four,moving,small,empty,nonempty,nz,sz,good⟩ := cert F T big width geo branch
  refine ⟨r,f,z,four,moving,small,empty,nonempty,nz,sz,?_⟩
  intro k _ _ ρ char valid G
  obtain ⟨geom,rank,present⟩ := good k ρ char valid
  exact ⟨geom,rank,originalEndpoint_of_presentation wide char G geom rank present⟩

end DimensionGrowth.MovingRadical
