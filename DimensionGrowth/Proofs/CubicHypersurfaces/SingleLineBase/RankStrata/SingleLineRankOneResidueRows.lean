/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AdmissibleOpenPolynomial

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneNonoppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneDescendedMask
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ScalarPieceQuotientRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricOpposite
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankLocal
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair

/-! Lifting the actual nonopposite rows to the original vertex and endpoint
open. The arithmetic only needs the joint Fourier rows in the eight-variable
quotient on the bounded mask supplied by the geometric presentation. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineRankOneQuadric
open ExceptionalFour (traceTable)

def ResidueFamily := (k : Type) → [Field k] → (n : ℕ) → Poly k n → Prop

def OriginalRows (family : ResidueFamily) (n : ℕ) : Prop :=
  ∃ (C : ℝ) (b d p : ℕ),0<C ∧ 3≤p ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
    ∀ (F : Poly k n),geoForm 3 F → singularCodim F 3 → family k n F →
      ∃ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)),admissibleOpen H O b ∧
        ∀ ψ : AddChar k ℂ,ψ≠1 → rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | geomGrid O x}
          (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) (quotientFrequencyTable (n-8) traceTable) d C

/-- Row estimates on the geometric opens used by the descended mask. -/
def OpenGeometricEndpointRows : Prop :=
  ∀ a : ℕ, ∃ (C : ℝ) (d p : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
    ∀ (E : Endpoint k 8 4 4),E.H=forms (Alg k) → E.normalOpen⊆{x | x 1≠0} →
      complexity E.openSet a → complexity E.normalOpen (4+a) → algebraicSet E.openSetᶜ → ∀ ψ : AddChar k ℂ,ψ≠1 →
        rows (fun y : Vec k (8+8) ↦ E.original ψ (front y) (back y) true) traceTable d C

theorem liftRows {n b d : ℕ} :
    ∃ d' : ℕ,∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (W : Poly k 8)
      (P : Vec k n →ₗ[k] Vec k 8),Function.Surjective P → F=linearPullback P W →
      ∀ (H : Submodule (Alg k) (Vec (Alg k) 8)) (O : Set (Vec (Alg k) 8)),admissibleOpen H O b →
      ∀ (C : ℝ),0≤C → (∀ ψ : AddChar k ℂ,ψ≠1 → rows (fun z : Vec k (8+8) ↦
        scalarPiece ψ W {x | geomGrid O x} (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) traceTable d C) →
      let Q := (P.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
      admissibleOpen (H.comap Q) (Q ⁻¹' O) (n+b) ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
        rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | geomGrid (Q ⁻¹' O) x} (fun _ _ b r ↦ b*r*(b+r)≠0)
          (front z) (back z)) (quotientFrequencyTable (n-8) traceTable) d' C := by
  obtain ⟨d',lift⟩ := scalarPiece_quotientRows 8 n d
  refine ⟨d',?_⟩
  intro k _ _ F W P onto eq H O adm C cp base Q
  refine ⟨admissibleOpen_quotientPreimage P adm (geometricQuotient_surjective P onto),?_⟩
  intro ψ nt
  have mask : {x | geomGrid (Q ⁻¹' O) x}=P ⁻¹' {x | geomGrid O x} := by
    ext x
    change Q (extendVec (algebraMap k (Alg k)) x)∈O ↔ extendVec (algebraMap k (Alg k)) (P x)∈O
    rw [show Q (extendVec (algebraMap k (Alg k)) x)=_ from geometricQuotient_extendVec P x]
  rw [eq,mask]
  exact lift k P onto ψ nt W _ (fun _ _ b r ↦ b*r*(b+r)≠0) C traceTable cp (base ψ nt)

theorem originalRows_of_openGeometricEndpoint (arith : OpenGeometricEndpointRows) (n : ℕ) :
    OriginalRows (fun _ _ _ F ↦ presentation (geometric F)) n := by
  obtain ⟨b,build⟩ := descendedMask 8
  obtain ⟨C,d,p,cp,rows⟩ := arith b
  obtain ⟨d',up⟩ := liftRows (n:=n) (b:=b) (d:=d)
  refine ⟨C,n+b,d',max p 3,cp,le_max_right ..,?_⟩
  intro k _ _ high F geo cod model
  obtain ⟨_,W,P,onto,eq,gw,G,hom,L,sur,form⟩ := residueQuotient ((le_max_right ..).trans_lt high) geo cod model
  have cw := (singularCodim_surjectiveQuotient_of_pullback P onto eq 3).mp cod
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod])).mpr sur,sur⟩
  obtain ⟨O,U,adm,dom,keep,size,_⟩ := build k W gw.1 cw G hom L sur form
  have alg := admissibleOpen_complement_algebraic adm
  have stability := adm.2
  obtain ⟨complex,_,_,_,_,_,stable⟩ := adm
  let E : Endpoint k 8 4 4 := ⟨W,O,U,e,forms _,(normal G hom).quadratic,G,hom,fun x ↦ dom ▸ Iff.rfl,stable,form⟩
  have base := rows k ((le_max_left ..).trans_lt high) E rfl keep complex size alg
  simp only [original_pair_scalarPiece] at base
  obtain ⟨oa,all⟩ := up k F W P onto eq _ O ⟨complex,stability⟩ C cp.le base
  exact ⟨_,_,oa,all⟩

end DimensionGrowth.SingleLineRankOneQuadric
