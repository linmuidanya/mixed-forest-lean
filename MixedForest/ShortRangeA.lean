import MixedForest.ShortSchedule
namespace MixedForest
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem extendBand (k : Nat) (h : eachBelow k (fun j => cycleTable 6 (12+j))=true)
    (hi : cycleTable 6 (12+k)=true) :
    eachBelow (k+1) (fun j => cycleTable 6 (12+j))=true := by
  change (cycleTable 6 (12+k) && eachBelow k (fun j => cycleTable 6 (12+j)))=true
  rw [Bool.and_eq_true]; exact ⟨hi,h⟩

private theorem band12 : cycleTable 6 12=true := by decide +kernel
private theorem band13 : cycleTable 6 13=true := by decide +kernel
private theorem band14 : cycleTable 6 14=true := by decide +kernel
private theorem band15 : cycleTable 6 15=true := by decide +kernel
private theorem band16 : cycleTable 6 16=true := by decide +kernel
private theorem band17 : cycleTable 6 17=true := by decide +kernel
private theorem band18 : cycleTable 6 18=true := by decide +kernel
private theorem band19 : cycleTable 6 19=true := by decide +kernel
private theorem band20 : cycleTable 6 20=true := by decide +kernel
private theorem band21 : cycleTable 6 21=true := by decide +kernel
private theorem band22 : cycleTable 6 22=true := by decide +kernel
private theorem band23 : cycleTable 6 23=true := by decide +kernel
private theorem band24 : cycleTable 6 24=true := by decide +kernel
private theorem band25 : cycleTable 6 25=true := by decide +kernel
private theorem band26 : cycleTable 6 26=true := by decide +kernel
private theorem band27 : cycleTable 6 27=true := by decide +kernel
private theorem band28 : cycleTable 6 28=true := by decide +kernel
private theorem band29 : cycleTable 6 29=true := by decide +kernel
private theorem band30 : cycleTable 6 30=true := by decide +kernel
private theorem band31 : cycleTable 6 31=true := by decide +kernel
private theorem band32 : cycleTable 6 32=true := by decide +kernel
private theorem band33 : cycleTable 6 33=true := by decide +kernel
private theorem band34 : cycleTable 6 34=true := by decide +kernel
private theorem band35 : cycleTable 6 35=true := by decide +kernel
private theorem band36 : cycleTable 6 36=true := by decide +kernel
private theorem band37 : cycleTable 6 37=true := by decide +kernel
private theorem band38 : cycleTable 6 38=true := by decide +kernel
private theorem band39 : cycleTable 6 39=true := by decide +kernel
private theorem band40 : cycleTable 6 40=true := by decide +kernel
private theorem band41 : cycleTable 6 41=true := by decide +kernel
private theorem band42 : cycleTable 6 42=true := by decide +kernel
private theorem band43 : cycleTable 6 43=true := by decide +kernel
private theorem band44 : cycleTable 6 44=true := by decide +kernel
private theorem band45 : cycleTable 6 45=true := by decide +kernel
private theorem band46 : cycleTable 6 46=true := by decide +kernel
private theorem band47 : cycleTable 6 47=true := by decide +kernel
private theorem band48 : cycleTable 6 48=true := by decide +kernel
private theorem band49 : cycleTable 6 49=true := by decide +kernel
private theorem band50 : cycleTable 6 50=true := by decide +kernel
private theorem band51 : cycleTable 6 51=true := by decide +kernel
private theorem band52 : cycleTable 6 52=true := by decide +kernel
private theorem band53 : cycleTable 6 53=true := by decide +kernel
private theorem band54 : cycleTable 6 54=true := by decide +kernel
private theorem band55 : cycleTable 6 55=true := by decide +kernel
private theorem band56 : cycleTable 6 56=true := by decide +kernel
private theorem band57 : cycleTable 6 57=true := by decide +kernel
private theorem band58 : cycleTable 6 58=true := by decide +kernel
private theorem band59 : cycleTable 6 59=true := by decide +kernel
private theorem band60 : cycleTable 6 60=true := by decide +kernel
private theorem band61 : cycleTable 6 61=true := by decide +kernel
private theorem band62 : cycleTable 6 62=true := by decide +kernel
private theorem band63 : cycleTable 6 63=true := by decide +kernel

theorem checkedShort6 : cycleTest 6=true := by
  have h0 : eachBelow 0 (fun j => cycleTable 6 (12+j))=true := rfl
  have h1 := extendBand 0 h0 band12
  have h2 := extendBand 1 h1 band13
  have h3 := extendBand 2 h2 band14
  have h4 := extendBand 3 h3 band15
  have h5 := extendBand 4 h4 band16
  have h6 := extendBand 5 h5 band17
  have h7 := extendBand 6 h6 band18
  have h8 := extendBand 7 h7 band19
  have h9 := extendBand 8 h8 band20
  have h10 := extendBand 9 h9 band21
  have h11 := extendBand 10 h10 band22
  have h12 := extendBand 11 h11 band23
  have h13 := extendBand 12 h12 band24
  have h14 := extendBand 13 h13 band25
  have h15 := extendBand 14 h14 band26
  have h16 := extendBand 15 h15 band27
  have h17 := extendBand 16 h16 band28
  have h18 := extendBand 17 h17 band29
  have h19 := extendBand 18 h18 band30
  have h20 := extendBand 19 h19 band31
  have h21 := extendBand 20 h20 band32
  have h22 := extendBand 21 h21 band33
  have h23 := extendBand 22 h22 band34
  have h24 := extendBand 23 h23 band35
  have h25 := extendBand 24 h24 band36
  have h26 := extendBand 25 h25 band37
  have h27 := extendBand 26 h26 band38
  have h28 := extendBand 27 h27 band39
  have h29 := extendBand 28 h28 band40
  have h30 := extendBand 29 h29 band41
  have h31 := extendBand 30 h30 band42
  have h32 := extendBand 31 h31 band43
  have h33 := extendBand 32 h32 band44
  have h34 := extendBand 33 h33 band45
  have h35 := extendBand 34 h34 band46
  have h36 := extendBand 35 h35 band47
  have h37 := extendBand 36 h36 band48
  have h38 := extendBand 37 h37 band49
  have h39 := extendBand 38 h38 band50
  have h40 := extendBand 39 h39 band51
  have h41 := extendBand 40 h40 band52
  have h42 := extendBand 41 h41 band53
  have h43 := extendBand 42 h42 band54
  have h44 := extendBand 43 h43 band55
  have h45 := extendBand 44 h44 band56
  have h46 := extendBand 45 h45 band57
  have h47 := extendBand 46 h46 band58
  have h48 := extendBand 47 h47 band59
  have h49 := extendBand 48 h48 band60
  have h50 := extendBand 49 h49 band61
  have h51 := extendBand 50 h50 band62
  have h52 := extendBand 51 h51 band63
  exact h52
end MixedForest
