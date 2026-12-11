/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareBoundaryCoefficients
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagRemainingRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible

/-! The rank-six square normal form in the original finite residue
coordinates. Singular codimension supplies the two alternative leading
coefficients; the frame only records its quadratic and cubic terms. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def nineSquareResidueFrame {k : Type} [Field k] (F : Poly k 9) (H : Submodule k (Vec k 9)) : Prop :=
  ∃ (L : Vec k 9 ≃ₗ[k] Vec k 9) (M : Mat k 6) (e : Vec k 6) (c : Poly k 3),
    M.IsSymm ∧ M.det≠0 ∧ e≠0 ∧ c.IsHomogeneous 3 ∧
    (∀ v,v∈H ↔ back (m:=6) (n:=3) (L v) 0=0) ∧
    ∀ (x : Vec k 6) (t : Vec k 3),eval (L.symm (Fin.append x t)) F=
      t 0*quad M x+2*(t 1)^2*dot e x+eval t c

theorem nineSquareResidueFrame_rows (gauss : Claim.quadraticAndScalarSums) (moment : Claim.squareOutputMoment)
    (projection : Claim.projectScalarStrata) : ∃ (C : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (2:Alg k)],p₀<ringChar k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
    singularCodim F 3 → ∀ (H : Submodule k (Vec k 9)) (A S : Submodule (Alg k) (Vec (Alg k) 9)),
    normalFlag (geometric F) A S (baseSpace H) 6 → finrank (Alg k) S+3=9 → nineSquareResidueFrame F H →
    let O := {v : Vec (Alg k) 9 | v∉baseSpace H}
    admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
      if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  obtain ⟨p,j,C₀,cp,rows⟩ := NineRegular.squareNonoppositeRows gauss moment projection
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 j
  refine ⟨C₀,max 13 d,max p 3,?_⟩
  intro k _ _ _ _ char F hom eff cod H A S flag width frame O
  obtain ⟨L,M,e,c,sym,det,ne,hc,hyper,value⟩ := frame
  let G := linearPullback L.symm.toLinearMap F
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have gh := homogeneous_linearPullback L.symm.toLinearMap hom
  have geff : effective G=9 := (effective_le_variables G).antisymm
    (eff.symm.le.trans (eq ▸ effective_pullback_le_effective L.toLinearMap G))
  have gc := (singularCodim_surjectiveQuotient_of_pullback L.toLinearMap L.surjective eq 3).mp cod
  have normal (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=
      t 0*quad M x+2*(t 1)^2*dot e x+eval t c := by
    rw [show G=_ from rfl,eval_linearPullback]
    exact value x t
  have large : 3<ringChar k := (le_max_right ..).trans_lt char
  have size := large.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  let B (i : Fin 6) : Poly k 2 := C (e i)*X 0^2
  have bh (i) : (B i).IsHomogeneous 2 := ((isHomogeneous_X k (0:Fin 2)).pow 2).C_mul _
  have shape : NineRegular.squareScalarShape B c :=
    ⟨⟨e,ne,fun _ ↦ rfl⟩,NineRegular.squareOutput_leading_of_codim gh gc size.le M e c hc normal⟩
  have model (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=
      t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c := by
    have forms : (fun i ↦ eval ![t 1,t 2] (B i))=(t 1)^2 • e := by funext i;simp [B,mul_comm]
    rw [normal,forms]
    change _=t 0*quad M x+2*((t 1)^2 • e) ⬝ᵥ x+eval t c
    rw [smul_dotProduct,smul_eq_mul,mul_assoc]
    rfl
  have adm := quadricMarkedEndpointOpen_admissible hom eff flag width none
  have mask : quadricMarkedEndpointOpen (geometric F) A S (baseSpace H) 6 none=O := by
    ext v
    exact ⟨And.left,fun off ↦ ⟨off,fun _ bad ↦ (by decide : (6:ℕ)≠4) bad |>.elim⟩⟩
  rw [mask] at adm
  obtain ⟨cx,V,m,len,vh,cut,stable⟩ := adm
  refine ⟨⟨cx.enlarge (le_max_left ..),V,m,len.trans (le_max_left ..),vh,cut,stable⟩,?_⟩
  intro ψ nt
  let Q := {v : Vec k 9 | back (m:=6) (n:=3) v 0≠0}
  let keep := fun (_ _ : Vec k 9) (a r : k) ↦ a*r*(a+r)≠0
  have bound := rows k ((le_max_left ..).trans_lt char) size G gh geff M sym det B c bh hc shape model ψ nt
  have lifted := lift k L.toLinearMap L.surjective ψ nt G Q ∅ keep C₀ cp (by simpa [Q,keep] using bound)
  have hit : {x : Vec k 9 | geomGrid O x}=L ⁻¹' Q := by
    ext v
    change (v∉planeFieldPoints k (baseSpace H)) ↔ back (m:=6) (n:=3) (L v) 0≠0
    rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H,hyper]
  rw [hit]
  apply (lifted.enlarge (le_max_right ..)).of_norm_le
  intro z
  rw [←eq]
  by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) <;> simp [gone,keep]

end DimensionGrowth
