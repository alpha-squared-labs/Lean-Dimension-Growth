/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedSingle
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedSecondPlane
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedOriginalOpposite
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollResidueRows
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient

/-! The quotient, descended masks and projected quadratic system are
fixed before taking the diagonal and the two scalar transforms at the
large prime. Both original vertex and arbitrary residue frame are retained. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

structure ContractedResidue {k : Type} [Field k] {n : ℕ} (F : Poly k n) (b : ℕ) where
  endpoint : Endpoint k 8 4 4
  quotient : Vec k n →ₗ[k] Vec k 8
  onto : Function.Surjective quotient
  effective_eq : effective F=8
  equation : F=linearPullback quotient endpoint.F
  integral : geoForm 3 endpoint.F
  singular : singularCodim endpoint.F 3
  model : NormalForms (Alg k) 4 4
  outputs : endpoint.H=model.outputs
  residual : endpoint.G=model.residual
  generic : model.genericallyFinite
  baseLine : Submodule (Alg k) (Vec (Alg k) 4)
  baseDimension : finrank (Alg k) baseLine=2
  line : linearPoints baseLine⊆model.base
  exteriorFinite : (model.base \ linearPoints baseLine).Finite
  conjugates : Finset (Submodule (Alg k) (Vec (Alg k) 8))
  marked : contractedMark model baseLine endpoint conjugates
  normal_complexity : complexity endpoint.normalOpen b
  deleted : Submodule (Alg k) (Vec (Alg k) 8)
  admissible : admissibleOpen deleted endpoint.openSet b

/-- The original ground-field quotient and its descended open are
common to the uniform single estimate and the paired transform. -/
theorem contractedResidueSingle (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (n : ℕ) :
    ∃ (b p : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
      p<ringChar k → geoForm 3 F → contractedFamily F →
      ∃ D : ContractedResidue F b,∀ (ψ : AddChar k ℂ) (l : Vec k 8),ψ≠1 →
        ‖singleFT ψ (centered D.endpoint.F {x | geomGrid D.endpoint.openSet x}) l‖≤C*residueSize k^4 := by
  classical
  obtain ⟨b,p,C,pos,bound⟩ := contractedSingleTransform base ι orth
  let size := max b (2*(3*2^8))
  refine ⟨size,max p 3,C,pos,?_⟩
  rintro k _ _ F high geo ⟨cod,shape⟩
  obtain ⟨eff,G,L,onto,eq,geoG,M,model,gen,U,two,line,fin,y,ny,surface⟩ :=
    SingleLineCubicScroll.residueQuotient _ ((le_max_right ..).trans_lt high) geo cod shape
  have codG := (singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod
  obtain ⟨E,planes,ef,eh,eg,cx,nx,num,props,cover,_,mark,ft⟩ :=
    bound k ((le_max_left ..).trans_lt high) G codG M model gen U two line fin y ny surface
  let K := Alg k
  have noZero : (0 : Vec K 8)∉E.openSet := by
    intro inside
    have h := (E.open_eq 0).mp inside
    rw [map_zero] at h
    exact contractedMark_nonzero M U E planes mark 0 h M.quadraticValue_origin
  obtain ⟨P,hP,_⟩ := (cover 0).mp noZero
  have adm : admissibleOpen P E.openSet size := by
    refine ⟨cx.enlarge (le_max_left ..),planes.toList,Finset.mem_toList.mpr hP,?_,?_,?_,E.descent⟩
    · rw [Finset.length_toList]
      exact num.trans (le_max_right ..)
    · intro W hW
      have rank := (props W (Finset.mem_toList.mp hW)).1
      omega
    · ext z
      have h : z∉E.openSet ↔ ∃ W∈planes,z∈W := cover z
      simpa only [Set.mem_ofPred_eq,Finset.mem_toList,not_exists,not_and,not_not] using not_congr h
  let D : ContractedResidue F size := ⟨E,L,onto,eff,ef.symm ▸ eq,ef.symm ▸ geoG,ef.symm ▸ codG,M,eh,eg,gen,U,two,line,fin,planes,mark,
    nx.enlarge (le_max_left ..),P,adm⟩
  exact ⟨D,fun ψ l nt ↦ ef.symm ▸ ft ψ nt l⟩

end DimensionGrowth.LinePoint
