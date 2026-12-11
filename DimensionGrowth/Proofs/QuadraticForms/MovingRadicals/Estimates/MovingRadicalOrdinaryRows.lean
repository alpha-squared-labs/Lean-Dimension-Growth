/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOriginalHeight
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback

/-! The remaining `Claim.movingRadicals` input is a nonopposite finite-field table in the
effective variables. The endpoint divisor may be refined on the same
principal chart before the additive character is chosen. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.MovingRadical
open RegularRadical MovingEightPair

@[expose] def ordinaryRows (N : ℕ) : Prop :=
  ∃ b C p e : ℕ,∀ (k : Type) [Field k] [Fintype k],p<ringChar k → N<ringChar k →
    ∀ (r f : ℕ),4≤r → r+f<N → f≤3 → (f=0 → 5≤r ∧ N+8≤3*r) → (0<f → N+2≤3*r) →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),geoForm 3 F → effective F=N+2 → finrank k P.commonRadical=f →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) →
      (∀ t : Vec (Alg k) 2,(geometricMember P t).rank≤r) →
    ∀ (I : Fin r ↪ Fin N) (d : ℕ) (D : Poly k 2),r≤d → d≤r+2 → D.IsHomogeneous d → D≠0 →
      (∀ t,eval t D≠0 → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
      (0<f → ∃ a∈P.commonRadical,∀ t,eval t D≠0 → eval t (radicalOutput P a)≠0) →
      ∃ (u : ℕ) (E : Poly k 2),0<u ∧ u≤e ∧ E.IsHomogeneous u ∧ E≠0 ∧
        (∀ t,eval t E≠0 → eval t D≠0) ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
          fitsFifth (fun z ↦ if front z=0 then 0 else scalarPiece ψ F (endpoint {t | eval t E≠0})
            (fun _ _ a t ↦ a*t*(a+t)≠0) (front z) (back z)) C b

/-- Combine the selected endpoints with the original single transform,
low Hessian displacement locus and unmasked opposite table. -/
theorem residueCertificate_of_ordinaryRows (K : Type) [Field K] [NumberField K] (n N : ℕ)
    (seven : 7≤N) (rows : ordinaryRows N) : MovingRadical.residueCertificate K n N := by
  obtain ⟨b,C,p,e,ordinary⟩ := rows
  obtain ⟨v,opposite⟩ := MovingRadical.originalOppositeRows n N seven
  obtain ⟨a,lift⟩ := fitsFifth_scalarPiece_surjectivePullback (N+2) n b
  obtain ⟨d,cert⟩ := movingGeometricCertificate N seven K n
  let B := max (n+(2+e+1)) (max a v)
  refine ⟨B,C,max p N,d,?_⟩
  intro integral T big _ width g geo branch
  obtain ⟨r,f,z,four,moving,small,empty,active,nz,sz,good⟩ := cert integral T big width geo branch
  refine ⟨r,f,z,moving,fun h ↦ (empty h).2,active,nz,sz,?_⟩
  intro k _ _ ρ char valid
  have cp := (le_max_left p N).trans_lt char
  have cn := (le_max_right p N).trans_lt char
  let G := map ρ integral
  obtain ⟨geom,eff,shape⟩ := good k ρ valid
  change effective G=N+2 at eff
  change MovingRadical.originalRows N r f B C G
  have rankFour (eq : r=4) : 0<f := by
    by_contra! small
    have := (empty (by omega)).1
    omega
  obtain ⟨P,F,L,J,I,s,D,split,eqG,dim,form,floor,upper,lo,hi,hom,nd,chart,live,marked⟩ :=
    originalEndpoint_of_presentation seven cn G geom eff (originalPresentation seven four moving rankFour cn geom eff shape)
  have onto : Function.Surjective L := fun y ↦ ⟨J y,split y⟩
  have idMap : L.comp J=LinearMap.id := LinearMap.ext split
  have idPoly (H : Poly k (N+2)) : linearPullback (LinearMap.id : Vec k (N+2) →ₗ[k] _) H=H := by
    have axis (i : Fin (N+2)) : linearPullback (LinearMap.id : Vec k (N+2) →ₗ[k] _) (X i)=X i := by
      simp [linearPullback,linForm,LinearMap.toMatrix'_apply,Pi.single_apply,ite_mul]
    induction H using MvPolynomial.induction_on with
    | C a => simp [linearPullback]
    | add F H left right => rw [map_add,left,right]
    | mul_X F i left => rw [map_mul,left,axis]
  have read : linearPullback J G=F := by rw [eqG,←linearPullback_comp_apply,idMap,idPoly]
  have gf := splitQuotient_geoForm L J split geom (read ▸ homogeneous_linearPullback J geom.1) eqG
  have full : effective F=N+2 := le_antisymm (effective_le_variables F)
    (eff.symm.le.trans (eqG ▸ effective_pullback_le_effective L F))
  obtain ⟨u,E,pos,cap,homE,nzE,inside,table⟩ := ordinary k cp cn r f four moving small empty active
    P F gf full dim form floor upper I s D lo hi hom nd chart live
  obtain ⟨H,O,admissible,grid,single⟩ := marked u E pos homE nzE inside
  obtain ⟨complex,V,mark,len,hyp,openSet,stable⟩ := admissible
  have bound : n+(2+u+1)≤B := (show n+(2+u+1)≤n+(2+e+1) by omega).trans (le_max_left ..)
  have ab : admissibleOpen H O B := ⟨complex.enlarge bound,V,mark,len.trans bound,hyp,openSet,stable⟩
  have zero := surjectiveQuotient_vertex_of_effective L onto F eqG eff
  have low : codimAtLeast {h | (hessian (geometric G) h).rank≤2} 5 := by
    obtain ⟨Q,frame,all,_,⟨t,_,top⟩,_⟩ := shape
    let ι := algebraMap k (Alg k)
    have notzero (j : ℕ) (pos : 0<j) (sz : j<ringChar k) : (j:k)≠0 :=
      fun h ↦ sz.not_ge (Nat.le_of_dvd pos ((ringChar.spec k j).mp h))
    let : NeZero (2:Alg k) := ⟨by simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using (map_ne_zero ι).mpr (notzero 2 (by decide) (by omega))⟩
    let : NeZero (3:Alg k) := ⟨by simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using (map_ne_zero ι).mpr (notzero 3 (by decide) (by omega))⟩
    exact MovingRadical.lowHessianCodim (geom.1.map ι) Q frame all four ⟨t,top⟩
  refine ⟨H,O,ab,low,?_⟩
  intro ψ nt
  have top := opposite k G ψ cn geom eff nt r f four moving rankFour shape
  refine ⟨zero ▸ single ψ nt,?_,top.enlarge ((le_max_right ..).trans (le_max_right ..))⟩
  let cut := ({0} : Set (Vec k (N+2)))
  let keep := fun (_ _ : Vec k (N+2)) (a t : k) ↦ a*t*(a+t)≠0
  have pulled := lift k L onto ψ nt F (endpoint {t | eval t E≠0}) cut keep C (Nat.cast_nonneg C)
    (by simpa only [cut,Set.mem_singleton_iff,keep] using table ψ nt)
  rw [grid,zero,eqG]
  exact (by simpa only [cut,Set.mem_singleton_iff,SetLike.mem_coe,LinearMap.mem_ker,keep] using
    pulled : fitsFifth _ C a).enlarge ((le_max_left ..).trans (le_max_right ..))

/-- The full projective statement of `Claim.movingRadicals` now follows from the nonopposite
finite-field rows only on the effective moving pencil. -/
theorem movingRadicals_of_ordinaryRows (regular : Claim.largeRegularModuloRadical) (seven : Claim.cubicSevenfolds)
    (rows : ∀ N : ℕ,7≤N → ordinaryRows N) : Claim.movingRadicals :=
  movingRadicals_of_residueCertificates regular seven (fun K _ _ n N _ wide _ ↦
    MovingRadical.residueCertificate_of_ordinaryRows K n N wide (rows N wide))

end DimensionGrowth.MovingRadical
