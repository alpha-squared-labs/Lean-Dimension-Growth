/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalZeroCentre
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalOrdinaryRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! After removing the zero normal barycentre, all remaining local estimates in the count for
pencils regular modulo the common radical are on the full-effective split residue cubic. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical

@[expose] def nonzeroCentreRows (N : ℕ) : Prop :=
  ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k],p<ringChar k → N<ringChar k →
    ∀ (m : ℕ),4≤m → m<N → N≤m+3 →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),geoForm 3 F → effective F=N+2 →
      m+finrank k P.commonRadical=N →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      (∃ t : Vec k 2,t≠0 ∧ (P.matrix t).rank=m ∧ (P.matrix t).mulVecLin.ker=P.commonRadical) →
      (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) →
    ∀ ψ : AddChar k ℂ,ψ≠1 →
      fitsFifth (fun z ↦ if front z=0 then 0 else scalarPiece ψ F P.regularRadicalMask
        (fun h x a r ↦ a*r*(a+r)≠0 ∧ back (m:=N) (n:=2) (x+(r/(a+r)) • h)≠0) (front z) (back z)) C b

/-- Assemble zero and nonzero centres before pulling the whole ordinary
scalar table back to the original shift and frequency coordinates. -/
theorem ordinaryRows_of_nonzeroCentres (n N : ℕ) (seven : 7≤N) (remaining : nonzeroCentreRows N) :
    ordinaryScalarRows n N := by
  obtain ⟨d,C,p,rest⟩ := remaining
  obtain ⟨e,zero⟩ := zeroCentre_fitsFifth N seven
  obtain ⟨b,lift⟩ := fitsFifth_scalarPiece_surjectivePullback (N+2) n (e+d)
  refine ⟨b,2+C,p,?_⟩
  intro k _ _ char large G geo eff m four active small P F L R dim form split eq reg ranks ψ nt
  have nz (s : ℕ) (pos : 0<s) (small : s≤3) : (s:k)≠0 := fun z ↦
    (show s<ringChar k by omega).not_ge (Nat.le_of_dvd pos ((ringChar.spec k s).mp z))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  have onto : Function.Surjective L := fun x ↦ ⟨R x,split x⟩
  have idMap : L.comp R=LinearMap.id := LinearMap.ext split
  have idPoly (H : Poly k (N+2)) : linearPullback (LinearMap.id : Vec k (N+2) →ₗ[k] _) H=H := by
    have axis (i : Fin (N+2)) : linearPullback (LinearMap.id : Vec k (N+2) →ₗ[k] _) (X i)=X i := by
      simp [linearPullback,linForm,LinearMap.toMatrix'_apply,Pi.single_apply,ite_mul]
    induction H using MvPolynomial.induction_on with
    | C a => simp [linearPullback]
    | add f g hf hg => rw [map_add,hf,hg]
    | mul_X f i hf => rw [map_mul,hf,axis]
  have read : linearPullback R G=F := by rw [eq,←linearPullback_comp_apply,idMap,idPoly]
  have gf := splitQuotient_geoForm L R split geo (read ▸ homogeneous_linearPullback R geo.1) eq
  have full : effective F=N+2 := le_antisymm (effective_le_variables F)
    (eff.symm.le.trans (eq ▸ effective_pullback_le_effective L F))
  have other := rest k char large m four active small P F gf full dim form reg ranks ψ nt
  have total := fitsFifth_add (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg C) (zero k F gf.1 P form ψ nt) other
  let E := ({0} : Set (Vec k (N+2)))
  let keep := fun (_ _ : Vec k (N+2)) (a r : k) ↦ a*r*(a+r)≠0
  have table : fitsFifth (fun z ↦ if front z∈E then 0 else
      scalarPiece ψ F P.regularRadicalMask keep (front z) (back z)) (2+C) (e+d) := by
    convert total using 2
    rename_i z
    by_cases gone : front (m:=N+2) (n:=N+2) z=0
    · simp only [E,Set.mem_singleton_iff,gone,ite_true,zeroCentrePiece_zero,add_zero]
    · simpa only [E,Set.mem_singleton_iff,gone,ite_false,keep] using ordinary_split ψ F P (front z) (back z)
  have original := lift k L onto ψ nt F P.regularRadicalMask E keep (2+C) (by positivity) table
  rw [surjectiveQuotient_vertex_of_effective L onto F eq eff,eq]
  simpa only [E,Set.mem_singleton_iff,SetLike.mem_coe,LinearMap.mem_ker,keep,Nat.cast_add,Nat.cast_ofNat] using original

/-- For the projective estimate, it remains to bound the nonzero normal
centres of the ordinary sum in the effective quotient. -/
theorem largeRegularModuloRadical_of_nonzeroCentres (ordinary : Claim.largeRegularPencil)
    (seven : Claim.cubicSevenfolds) (rows : ∀ N : ℕ,7≤N → nonzeroCentreRows N) :
    Claim.largeRegularModuloRadical :=
  largeRegularModuloRadical_of_ordinaryRows ordinary seven (fun n N _ width _ ↦
    ordinaryRows_of_nonzeroCentres n N width (rows N width))

end DimensionGrowth.RegularRadical
