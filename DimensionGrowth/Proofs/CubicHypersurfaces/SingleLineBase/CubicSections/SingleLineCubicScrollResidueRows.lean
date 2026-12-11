/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollOriginalRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollMask
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoHessianRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! A single descended mask for every additive character, pulled back
from the original-field eight-dimensional quotient with all vertex
coordinates retained in the displacement and frequency table. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k] {n : ℕ}

theorem residueQuotient [Fintype k] {F : Poly k n} (system : NormalForms (Alg k) 4 4 → Prop) (char : 3<ringChar k)
    (geo : geoForm 3 F) (cod : singularCodim F 3) (model : geomNormal F 4 4 system) :
    effective F=8 ∧ ∃ (W : Poly k 8) (P : Vec k n →ₗ[k] Vec k 8),Function.Surjective P ∧
      F=linearPullback P W ∧ geoForm 3 W ∧ geomNormal W 4 4 system := by
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun z ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp z))
  let : NeZero (2:Alg k) := ⟨by simpa only [Nat.cast_ofNat,map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (nz 2 (by decide) (by decide))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [Nat.cast_ofNat,map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (nz 3 (by decide) (by decide))⟩
  obtain ⟨M,⟨L,onto,values⟩,shape⟩ := model
  obtain ⟨d,dim,ar⟩ := cod
  have eff := SingleLineRankOneQuadric.fourNormal_effective (geo.1.map _) M ⟨L,onto,values⟩ dim (by omega)
  have every (W : Poly (Alg k) 8) (m : M.hasModel W) : effective W=8 := by
    obtain ⟨J,sj,eq⟩ := m
    have rk : finrank (Alg k) (Vec (Alg k) 8)=finrank (Alg k) (Vec (Alg k) 4 × Vec (Alg k) 4) := by simp [finrank_prod]
    let E := LinearEquiv.ofBijective J ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rk).mpr sj,sj⟩
    let R := E.symm.toLinearMap.comp L
    have h (x) : eval x (geometric F)=eval (R x) W := by
      rw [eq,show J (R x)=L x from E.apply_symm_apply _]
      exact values x
    exact (surjectiveQuotient_effective R (E.symm.surjective.comp onto) h).symm.trans eff
  obtain ⟨rk,W,P,sp,eq,gw,N,has,nh⟩ := normalForms_residueQuotient (fun A ↦ A=M)
    (fun _ W equal has _ ↦ every W (equal ▸ has)) char geo ⟨M,⟨L,onto,values⟩,rfl⟩
  subst N
  exact ⟨rk,W,P,sp,eq,gw,M,has,shape⟩

private theorem recoveredModel (E : Endpoint k 8 4 4) (M : NormalForms (Alg k) 4 4)
    (hout : E.H=M.outputs) (hres : E.G=M.residual) (ind : LinearIndependent (Alg k) E.H) :
    endpointNormalForms E ind=M := by
  cases M
  simp_all only [endpointNormalForms]

set_option maxHeartbeats 700000 in
/-- The deleted set is fixed before choosing the original residue-field character. -/
theorem residueNonoppositeRows_of_open (H : EtaleData) (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) (n : ℕ) :
    ∃ (C : ℝ) (d z p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k n),geoForm 3 F → singularCodim F 3 →
      geomNormal F 4 4 NormalForms.singleLineCubicImage →
      ∃ Z : Set (Vec (Alg k) n),complexity Z z ∧ codimAtLeast Z 2 ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun y : Vec k (n+n) ↦ scalarPiece ψ F {x | ¬geomGrid Z x}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front y) (back y))
        (quotientFrequencyTable (n-8) ExceptionalFour.traceTable) d C := by
  obtain ⟨a,mask⟩ := conjugateEndpoint 8 4
  obtain ⟨r,m,mp,estimate⟩ := DimensionGrowth.EndpointOrthogonality.eightPairedEstimate_of_open hEndpointOrthogonality a
  obtain ⟨C,b,p,pos,base⟩ := originalNonoppositeRows_of_pairEstimate H fourier fibre a m mp
  obtain ⟨d,lift⟩ := scalarPiece_quotientRows 8 n b
  refine ⟨C,d,n+(8+(3*2^8)*(8+(8+1)+1)),max (max p r) 3,pos,?_⟩
  intro k _ _ high F geo cod shape
  have char : 3<ringChar k := (le_max_right ..).trans_lt high
  have odd : ringChar k≠2 := by omega
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨_,G,L,sur,eq,gg,⟨M,⟨J,sj,form⟩,cubic⟩⟩ := residueQuotient _ char geo cod shape
  have gc := (singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp cod
  let e := LinearEquiv.ofBijective J ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod])).mpr sj,sj⟩
  obtain ⟨E,hf,_,hout,hres,cx,_,off,cut,del,spaces,_,cover,_⟩ :=
    mask k G M e gg.1 (by decide) form cubic.1.1 gc
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let Z := P ⁻¹' E.openSetᶜ
  refine ⟨Z,complexity_linearPullback P del,codimAtLeast_surjectivePreimage P (geometricQuotient_surjective L sur) cut,?_⟩
  have ind : LinearIndependent (Alg k) E.H := hout.symm ▸ M.independent
  have same := recoveredModel E M hout hres ind
  intro ψ nt
  have high' : max p r < ringChar k := (le_max_left ..).trans_lt high
  have pair := estimate k ((le_max_right ..).trans_lt high') E cx
    (finiteSubspaceUnion_algebraic spaces cover) ψ nt
  have original := base k ((le_max_left ..).trans_lt high') E ind (same.symm ▸ cubic)
    (same.symm ▸ off) cx ψ nt pair
  let O := {x | geomGrid E.openSet x}
  have maskEq : {x | ¬geomGrid Z x}=L ⁻¹' O := by
    ext x
    change (¬(P (extendVec (algebraMap k (Alg k)) x)∉E.openSet)) ↔ _
    rw [geometricQuotient_extendVec,not_not]
    rfl
  have fixed : rows (fun y : Vec k (8+8) ↦ scalarPiece ψ G O (fun _ _ b r ↦ b*r*(b+r)≠0)
      (front y) (back y)) ExceptionalFour.traceTable b C := by
    simpa only [original_pair_scalarPiece,hf] using original
  rw [eq,maskEq]
  exact lift k L sur ψ nt G O (fun _ _ b r ↦ b*r*(b+r)≠0) C ExceptionalFour.traceTable pos.le fixed

theorem residueNonoppositeRows (H : EtaleData) (hEndpointOrthogonality : Claim.nonsplitOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) (n : ℕ) :
    ∃ (C : ℝ) (d z p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k n),geoForm 3 F → singularCodim F 3 →
      geomNormal F 4 4 NormalForms.singleLineCubicImage →
      ∃ Z : Set (Vec (Alg k) n),complexity Z z ∧ codimAtLeast Z 2 ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun y : Vec k (n+n) ↦ scalarPiece ψ F {x | ¬geomGrid Z x}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front y) (back y))
        (quotientFrequencyTable (n-8) ExceptionalFour.traceTable) d C :=
  residueNonoppositeRows_of_open H hEndpointOrthogonality fourier fibre n

end DimensionGrowth.SingleLineCubicScroll
