/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalResiduePresentation
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! The marked endpoint open and the rank-at-most-two Hessian locus on the original residue grid
of the count for pencils regular modulo the common radical, at the same bounded good prime as the
split regular-modulo-radical pencil. -/

public noncomputable section
open Matrix Module MvPolynomial NumberField
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] {n N m : ℕ}

/-- The geometric part of the regular quotient pencil local data at one prime. -/
@[expose] def residueGeometry (N m b : ℕ) (G : Poly k n) : Prop :=
  ∃ (P : Pencil k N) (F : Poly k (N+2))
      (L : Vec k n →ₗ[k] Vec k (N+2)) (R : Vec k (N+2) →ₗ[k] Vec k n),
    m+finrank k P.commonRadical=N ∧
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) ∧
    (∀ y,L (R y)=y) ∧ G=linearPullback L F ∧
    (∃ t : Vec k 2,t≠0 ∧ (P.matrix t).rank=m ∧ (P.matrix t).mulVecLin.ker=P.commonRadical) ∧
    (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) ∧
    ∃ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)),
      admissibleOpen H O b ∧ {x | geomGrid O x}=L ⁻¹' P.regularRadicalMask ∧
      codimAtLeast {h | (hessian (geometric G) h).rank≤2} 5

/-- Lift the projective line deletion through the actual normal quotient.
The active binary outputs come from the injectivity of the radical polar
map at full effective rank. -/
theorem originalGeometry [Fintype k] (five : 5≤N) (four : 4≤m) (active : m<N) (char : N<ringChar k)
    {G : Poly k n} (geo : geoForm 3 G) (eff : effective G=N+2) (shape : geometricModel N m (geometric G)) :
    residueGeometry N m (n+(2+(N+2)+1)) G := by
  obtain ⟨P,F,L,R,dim,model,split,eq,regular,allRanks⟩ := originalPresentation five (by omega) char geo eff shape
  obtain ⟨A,frame,floor,stack,p,rp,peak⟩ := shape
  have nz (i : ℕ) (positive : 0 < i) (small : i < ringChar k) : (i:k)≠0 :=
    fun zero ↦ small.not_ge (Nat.le_of_dvd positive ((ringChar.spec k i).mp zero))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by omega)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by omega)⟩
  let ι := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  have low := lowHessianCodim (geo.1.map ι) A frame floor (by omega : 3≤m)
    (stack ▸ stacked_rank_add_radical A) ⟨p,peak⟩
  let e := splitEndpointCoordinates k N 2
  let C := e.toLinearMap.comp L
  have onto : Function.Surjective C := e.surjective.comp (fun t ↦ ⟨R t,split t⟩)
  have groundModel : P.hasModel G := ⟨C,onto,fun x ↦ by
    have v := model (C x).1 (C x).2
    change eval (e.symm (e (L x))) F=_ at v
    rw [e.symm_apply_apply] at v
    exact (eq ▸ eval_linearPullback L x F).trans v⟩
  have injectiveOutput := P.commonRadical_output_ne_zero_of_translations (fun h ↦ vertex_of_cubic_translations geo.1 h) eff groundModel
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank k P.commonRadical))
  obtain ⟨s,ns,atRank,kernel⟩ := regular
  obtain ⟨H,O,admissible,grid⟩ := normalMask P (by omega : 0<m) dim ⟨s,atRank⟩ ⟨a,ha,injectiveOutput a ha na⟩
  let normal := (LinearMap.snd k (Vec k N) (Vec k 2)).comp C
  have sur : Function.Surjective normal := Prod.snd_surjective.comp onto
  let B := geometricMap normal
  obtain ⟨complex,V,mark,len,hyper,opens,stable⟩ := admissibleOpen_quotientPreimage normal admissible
    (geometricQuotient_surjective normal sur)
  have incl : n+(2+(m+2)+1)≤n+(2+(N+2)+1) := by omega
  refine ⟨P,F,L,R,dim,model,split,eq,⟨s,ns,atRank,kernel⟩,allRanks,H.comap B,B ⁻¹' O,
    ⟨complex.enlarge incl,V,mark,len.trans incl,hyper,opens,stable⟩,?_,low⟩
  ext x
  change B (extendVec ι x)∈O ↔ _
  rw [geometricQuotient_extendVec]
  exact grid (normal x)

/-- The explicit uniform complexity and the bounded norm depend only on
the dimensions and the fixed number field. Both scalar row estimates can
use this same original open and original cubic. -/
theorem residueGeometryCertificate (K : Type) [Field K] [NumberField K] (n N : ℕ) (five : 5≤N) :
    ∃ d : ℕ,∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → pencilCase g N Pencil.positiveRegularKernel →
      ∃ (m : ℕ) (z : 𝓞 K),4≤m ∧ m<N ∧ N≤m+3 ∧ z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^d ∧
        ∀ (k : Type) [Field k] [Fintype k] (ρ : 𝓞 K →+* k),N<ringChar k → ρ z≠0 →
          let G := map ρ F
          geoForm 3 G ∧ effective G=N+2 ∧ residueGeometry N m (n+(2+(N+2)+1)) G := by
  obtain ⟨d,certificate⟩ := positiveGeometricCertificate N K n
  refine ⟨d,?_⟩
  intro F T big width g geo branch
  obtain ⟨m,z,four,active,small,nz,sz,good⟩ := certificate F T big width geo branch
  refine ⟨m,z,four,active,small,nz,sz,?_⟩
  intro k _ _ ρ char valid G
  obtain ⟨geom,rank,shape⟩ := good k ρ valid
  exact ⟨geom,rank,originalGeometry five four active char geom rank shape⟩

end DimensionGrowth.RegularRadical
