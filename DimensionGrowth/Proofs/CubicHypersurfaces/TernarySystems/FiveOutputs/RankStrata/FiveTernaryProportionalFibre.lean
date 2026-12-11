/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryProportionalSums
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalChart

/-! The two disjoint pieces of the proportional square-centre fibre,
including both endpoint and all three scalar masks. -/

@[expose] public noncomputable section
open Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def squareBoundaryPoint (p : Vec k 3) (μ s r : k) : Vec k (3+2) :=
  Fin.append (squareCentreEndpointPoint p s 0) ![squareBoundaryScalar μ s r,r]

def squareInteriorPoint (p : Vec k 3) (μ s y : k) : Vec k (3+2) :=
  Fin.append (squareCentreEndpointPoint p s y) ![μ/s,-μ/(s+1)]

private theorem squareBoundaryOpen_iff (μ s r : k) (ns : s≠0) (nt : s+1≠0) :
    squareBoundaryOpen μ s r ↔ squareBoundaryScalar μ s r*r*(squareBoundaryScalar μ s r+r)≠0 := by
  have added : squareBoundaryScalar μ s r+r= -(μ+r*(2*s+1))/s^2 := by
    unfold squareBoundaryScalar;field_simp;ring
  rw [added]
  unfold squareBoundaryOpen squareBoundaryScalar
  simp only [mul_ne_zero_iff,div_ne_zero_iff,neg_ne_zero]
  have nsq := pow_ne_zero 2 ns
  tauto

private theorem squareInteriorScalars (μ s : k) (ns : s≠0) (nt : s+1≠0) :
    (μ/s)*s^2+(-μ/(s+1))*(s+1)^2= -μ ∧ (μ/s)*s+(-μ/(s+1))*(s+1)=0 ∧
      ((μ/s)*(-μ/(s+1))*(μ/s+(-μ/(s+1)))≠0 ↔ μ≠0) := by
  have add : μ/s+(-μ/(s+1))=μ/(s*(s+1)) := by field_simp;ring
  refine ⟨?_,?_,?_⟩
  · field_simp;ring
  · field_simp;ring
  · simp [add,ns,nt]

private theorem squareCentreCoordinates_injective (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0)
    {s y t z : k} (eq : squareCentreEndpointPoint p s y=squareCentreEndpointPoint p t z) : s=t ∧ y=z := by
  have st : s=t := P.elim (fun nz ↦ mul_right_cancel₀ nz (congrFun eq 0))
    (fun nz ↦ mul_right_cancel₀ nz (congrFun eq 1))
  subst t
  exact ⟨rfl,add_right_cancel (congrFun eq 2)⟩

private theorem squareCentrePair_iff (M : NormalForms k 3 5) (model : ∀ x,M.mapValue x=ternarySquareCentreMap x)
    (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0) (μ s y b r : k) :
    Fin.append (squareCentreEndpointPoint p s y) ![b,r]∈twoEndpointFiber M p (squareCentreFrequency p μ 0) ↔
      b*r*(b+r)≠0 ∧ s≠0 ∧ s+1≠0 ∧ b*s^2+r*(s+1)^2= -μ ∧ (y=0 ∨ b*s+r*(s+1)=0) := by
  let x := squareCentreEndpointPoint p s y
  change back (Fin.append x ![b,r]) 0*back (Fin.append x ![b,r]) 1*(back (Fin.append x ![b,r]) 0+back (Fin.append x ![b,r]) 1)≠0 ∧
    M.mapValue (front (Fin.append x ![b,r]))≠0 ∧ M.mapValue (front (Fin.append x ![b,r])+p)≠0 ∧ _ ↔ _
  simp only [show front (Fin.append x ![b,r])=x from funext (Fin.append_left x ![b,r]),
    show back (Fin.append x ![b,r])=![b,r] from funext (Fin.append_right x ![b,r]),Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,model,x]
  rw [squareCentrePoint_nonzero p P s y,show ternarySquareCentreMap (squareCentreEndpointPoint p s y+p)≠0 ↔ s+1≠0 by
    rw [squareCentreEndpointPoint_add,squareCentrePoint_nonzero p P],squareCentrePoint_equations p μ 0 s y b r P,neg_zero,mul_eq_zero]

/-- Complete parameterization of the proportional endpoint fibre by the
radial piece with y=0 and the piece with y nonzero. -/
theorem fiveTernary_proportional_fibre (M : NormalForms k 3 5) (model : ∀ x,M.mapValue x=ternarySquareCentreMap x)
    (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0) (μ : k) (z : Vec k (3+2)) :
    z∈twoEndpointFiber M p (squareCentreFrequency p μ 0) ↔
      (∃ s r,squareBoundaryOpen μ s r ∧ z=squareBoundaryPoint p μ s r) ∨
      (∃ s y,squareInteriorOpen μ s y ∧ z=squareInteriorPoint p μ s y) := by
  constructor
  · intro hz
    let x : Vec k 3 := front z
    let b := back z 0
    let r := back z 1
    have parts : Fin.append x ![b,r]=z := by
      rw [show (![b,r]:Vec k 2)=back z from funext (fun i ↦ by fin_cases i <;> rfl)]
      exact Fin.append_castAdd_natAdd
    have br : b*r*(b+r)≠0 := hz.1
    have eq : b • ternarySquareCentreMap x+r • ternarySquareCentreMap (x+p)= -squareCentreFrequency p μ 0 := by
      rw [←model,←model]; exact hz.2.2.2
    have aligned := squareCentre_column (b+r) b r (x 0) (p 0) (x 1) (p 1) μ (mul_ne_zero_iff.mp br).2 rfl
      (congrFun eq 0) (congrFun eq 1) (congrFun eq 2)
    have par : ∃ s,x 0=s*p 0 ∧ x 1=s*p 1 := by
      rcases P with nx|ny
      · refine ⟨x 0/p 0,(div_mul_cancel₀ _ nx).symm,?_⟩;field_simp;linear_combination -aligned
      · refine ⟨x 1/p 1,?_,(div_mul_cancel₀ _ ny).symm⟩;field_simp;linear_combination aligned
    obtain ⟨s,first,second⟩ := par
    let y := x 2-p 2*s
    have centre : x=squareCentreEndpointPoint p s y := by
      funext j;fin_cases j
      · exact first
      · exact second
      · change x 2=x 2-p 2*s+p 2*s;ring
    have inside : Fin.append (squareCentreEndpointPoint p s y) ![b,r]∈twoEndpointFiber M p (squareCentreFrequency p μ 0) := by
      rw [←centre,parts];exact hz
    obtain ⟨_,ns,nt,quad,rad⟩ := (squareCentrePair_iff M model p P μ s y b r).mp inside
    by_cases zero : y=0
    · have firstScalar : b=squareBoundaryScalar μ s r := (eq_div_iff (pow_ne_zero 2 ns)).mpr (by linear_combination quad)
      refine Or.inl ⟨s,r,(squareBoundaryOpen_iff μ s r ns nt).mpr (firstScalar ▸ br),?_⟩
      simpa only [squareBoundaryPoint,centre,zero,firstScalar] using parts.symm
    · have lin := rad.resolve_left zero
      have rightScalar : r= -μ/(s+1) := (eq_div_iff nt).mpr (by linear_combination quad-s*lin)
      have leftScalar : b=μ/s := (eq_div_iff ns).mpr (by linear_combination (s+1)*lin-quad)
      have active := ((squareInteriorScalars μ s ns nt).2.2).mp (leftScalar ▸ rightScalar ▸ br)
      exact Or.inr ⟨s,y,⟨active,ns,nt,zero⟩,by simpa only [squareInteriorPoint,centre,leftScalar,rightScalar] using parts.symm⟩
  · rintro (⟨s,r,mask,rfl⟩|⟨s,y,mask,rfl⟩)
    · have ns := mask.1
      have nt := mask.2.1
      apply (squareCentrePair_iff M model p P μ s 0 _ r).mpr
      refine ⟨(squareBoundaryOpen_iff μ s r ns nt).mp mask,ns,nt,?_,Or.inl rfl⟩
      unfold squareBoundaryScalar;field_simp;ring
    · obtain ⟨nm,ns,nt,_⟩ := mask
      obtain ⟨quad,lin,br⟩ := squareInteriorScalars μ s ns nt
      exact (squareCentrePair_iff M model p P μ s y _ _).mpr ⟨br.mpr nm,ns,nt,quad,Or.inr lin⟩

/-- Integration of an arbitrary weight over the two charts, with each
rational endpoint counted exactly once. -/
theorem fiveTernary_proportional_reindex [Fintype k] (M : NormalForms k 3 5)
    (model : ∀ x,M.mapValue x=ternarySquareCentreMap x)
    (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0) (μ : k) (g : Vec k (3+2) → ℂ) :
    (∑ z : Vec k (3+2),if z∈twoEndpointFiber M p (squareCentreFrequency p μ 0) then g z else 0)=
      (∑ s : k,∑ r : k,if squareBoundaryOpen μ s r then g (squareBoundaryPoint p μ s r) else 0)+
      ∑ s : k,∑ y : k,if squareInteriorOpen μ s y then g (squareInteriorPoint p μ s y) else 0 := by
  let F : (k×k) ⊕ (k×k) → Vec k (3+2) := Sum.elim
    (fun a ↦ squareBoundaryPoint p μ a.1 a.2) (fun a ↦ squareInteriorPoint p μ a.1 a.2)
  let keep : (k×k) ⊕ (k×k) → Prop := Sum.elim
    (fun a ↦ squareBoundaryOpen μ a.1 a.2) (fun a ↦ squareInteriorOpen μ a.1 a.2)
  let T := Finset.univ.filter keep
  let S := Finset.univ.filter (fun z ↦ z∈twoEndpointFiber M p (squareCentreFrequency p μ 0))
  have coordinates {s y t z : k} {b c : Vec k 2}
      (eq : Fin.append (squareCentreEndpointPoint p s y) b=Fin.append (squareCentreEndpointPoint p t z) c) :
      s=t ∧ y=z := squareCentreCoordinates_injective p P (funext fun i ↦ by
        simpa only [Fin.append_left] using congrFun eq (i.castAdd 2))
  have disjoint {s r t y : k} (nz : squareInteriorOpen μ t y)
      (eq : squareBoundaryPoint p μ s r=squareInteriorPoint p μ t y) : False :=
    nz.2.2.2 (coordinates (b:=![squareBoundaryScalar μ s r,r]) (c:=![μ/t,-μ/(t+1)]) (by exact eq)).2.symm
  have reindex : (∑ a∈T,g (F a))=∑ z∈S,g z := by
    apply Finset.sum_bij (fun a _ ↦ F a)
    · intro a ha
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fiveTernary_proportional_fibre M model p P μ _).mpr ?_⟩
      cases a with
      | inl a => exact Or.inl ⟨_,_,(Finset.mem_filter.mp ha).2,rfl⟩
      | inr a => exact Or.inr ⟨_,_,(Finset.mem_filter.mp ha).2,rfl⟩
    · rintro (⟨s,r⟩|⟨s,y⟩) hs (⟨t,d⟩|⟨t,z⟩) ht eq
      · apply congrArg Sum.inl
        exact Prod.ext (coordinates (b:=![squareBoundaryScalar μ s r,r]) (c:=![squareBoundaryScalar μ t d,d]) (by exact eq)).1
          (by simpa only [F,Sum.elim_inl,squareBoundaryPoint,Fin.append_right,Matrix.cons_val_one,Matrix.cons_val_fin_one]
                using congrFun eq ((1 : Fin 2).natAdd 3))
      · exact (disjoint (Finset.mem_filter.mp ht).2 eq).elim
      · exact (disjoint (Finset.mem_filter.mp hs).2 eq.symm).elim
      · apply congrArg Sum.inr
        obtain ⟨st,yz⟩ := coordinates (b:=![μ/s,-μ/(s+1)]) (c:=![μ/t,-μ/(t+1)]) (by exact eq)
        exact Prod.ext st yz
    · intro z hz
      rcases (fiveTernary_proportional_fibre M model p P μ z).mp (Finset.mem_filter.mp hz).2 with
        ⟨s,r,h,rfl⟩|⟨s,y,h,rfl⟩
      · exact ⟨Sum.inl (s,r),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
      · exact ⟨Sum.inr (s,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · exact fun _ _ ↦ rfl
  rw [show (∑ z : Vec k (3+2),if z∈twoEndpointFiber M p (squareCentreFrequency p μ 0) then g z else 0)=
    ∑ z∈S,g z by simp only [S,Finset.sum_filter],←reindex]
  dsimp only [T]
  rw [Finset.sum_filter,Fintype.sum_sum_type]
  simp only [keep,F,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type]
  congr 1

end DimensionGrowth
