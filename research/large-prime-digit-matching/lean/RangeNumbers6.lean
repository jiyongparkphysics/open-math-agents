import RangeIndex
import RationalRecords
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace RationalSparse.Range
def tree000 : Tree := .b 5 [.b 5 [.c [5,7,39,33,8,3],.c [5,7,39,33,8,40],.c [5,7,39,1,8,22],.c [5,7,39,1,6,24],.c [5,7,39,1,8,22],.c [5,23,1,6,24,19],.c [5,7,39,1,6,24]],.b 5 [.c [5,7,39,8,3,33],.c [5,7,39,8,1,22],.c [5,7,39,1,8,33],.c [5,7,39,1,6,24],.c [5,7,39,1,8,19],.c [5,23,1,6,19,24],.c [5,7,39,1,6,24]],.b 5 [.c [5,7,39,3,8,17],.c [5,7,39,3,8,17],.c [5,7,39,1,8,20],.c [5,7,39,1,6,24],.c [5,7,39,1,8,18],.c [5,23,1,6,24,33],.c [5,7,39,1,6,24]],.b 5 [.c [5,7,39,8,3,17],.c [5,7,39,8,3,17],.c [5,7,39,1,8,19],.c [5,7,39,1,6,33],.c [5,7,39,8,1,40],.c [5,23,1,6,19,33],.c [5,7,39,1,6,33]],.b 5 [.c [5,7,39,3,8,17],.c [5,7,39,3,8,17],.c [5,7,39,1,8,20],.c [5,7,39,1,6,20],.c [5,7,39,1,8,18],.c [5,23,1,6,24,38],.c [5,7,39,1,6,18]],.b 5 [.c [5,7,39,8,3,17],.c [5,7,39,8,3,17],.c [5,7,39,1,8,19],.c [5,7,39,1,6,20],.c [5,7,39,1,8,18],.c [5,39,1,6,19,24],.c [5,7,39,1,6,18]],.b 5 [.c [5,7,39,8,3,17],.c [5,7,39,8,3,17],.c [5,7,39,8,1,19],.c [5,7,39,40,1,33],.c [5,7,39,8,1,19],.c [5,23,8,1,40,33],.c [5,7,39,40,1,6]]]
theorem pass000 : Refutes rec000 := from_check rec000 tree000 (by decide +kernel)
def tree002 : Tree := .b 7 [.b 7 [.c [7,33,4,3,21,36],.c [7,33,36,1,6,26],.c [7,1,4,22,21,36],.c [7,1,6,20,21,33],.c [7,1,4,22,21,36],.c [7,1,4,22,21,36],.c [7,1,4,22,21,36]],.b 7 [.c [7,4,3,26,36,17],.c [7,33,36,1,6,26],.c [7,1,4,33,36,19],.c [7,1,6,21,33,20],.c [7,1,4,33,36,19],.c [7,4,1,33,36,19],.c [7,4,1,33,36,19]],.b 7 [.c [7,3,4,26,17,36],.c [7,3,10,20,17,35],.c [7,1,4,21,33,22],.c [7,1,6,20,21,33],.c [7,1,4,21,33,22],.c [7,1,4,21,33,22],.c [7,1,6,20,21,33]],.b 7 [.c [7,4,3,17,26,35],.c [7,36,33,1,6,26],.c [7,4,1,19,26,33],.c [7,36,1,6,21,33],.c [7,4,1,19,26,33],.c [7,4,1,19,26,33],.c [7,4,36,1,33,19]],.b 7 [.c [7,4,5,22,17,35],.c [7,5,6,20,17,35],.c [7,1,4,19,33,26],.c [7,1,10,20,19,33],.c [7,1,4,19,33,26],.c [7,1,10,20,19,33],.c [7,1,4,19,33,26]],.b 7 [.c [7,3,4,17,26,35],.c [7,3,10,17,20,35],.c [7,1,4,21,33,36],.c [7,1,6,21,20,33],.c [7,1,6,20,21,33],.c [7,1,4,21,33,36],.c [7,1,6,21,20,33]],.b 7 [.c [7,4,5,17,22,36],.c [7,5,6,17,20,35],.c [7,1,10,19,20,33],.c [7,10,1,19,20,38],.c [7,1,4,19,33,36],.c [7,1,10,19,20,33],.c [7,4,22,3,17,34]]]
theorem pass002 : Refutes rec002 := from_check rec002 tree002 (by decide +kernel)
def tree007 : Tree := .b 5 [.b 5 [.c [5,7,39,9,19,33],.c [5,7,39,9,19,33],.c [5,7,39,9,41,1],.c [5,7,39,9,1,8],.c [5,23,9,1,8,19],.c [5,7,39,9,1,19],.c [5,7,39,3,25,35]],.b 5 [.c [5,7,39,9,41,19],.c [5,7,39,9,41,19],.c [5,7,39,9,41,1],.c [5,7,39,9,41,19],.c [5,23,9,41,19,1],.c [5,7,39,9,41,19],.c [5,7,39,25,35,3]],.b 5 [.c [5,7,39,3,41,8],.c [5,7,39,3,25,8],.c [5,7,39,9,41,1],.c [5,7,39,3,25,33],.c [5,23,3,25,2,17],.c [5,7,39,3,25,2],.c [5,7,39,3,25,33]],.b 5 [.c [5,7,39,9,41,19],.c [5,7,39,8,9,41],.c [5,7,39,9,41,1],.c [5,7,39,9,41,19],.c [5,23,9,41,19,1],.c [5,7,39,9,41,19],.c [5,7,39,25,35,3]],.c [5,23,9,19,1,8,18],.b 5 [.c [5,7,39,8,9,41],.c [5,7,39,8,9,41],.c [5,7,39,8,1,9],.c [5,7,39,9,41,19],.c [5,23,8,1,9,19],.c [5,7,39,9,41,19],.c [5,7,39,8,1,19]],.b 5 [.c [5,7,39,9,41,19],.c [5,7,39,9,41,19],.c [5,7,39,9,41,1],.c [5,7,39,9,41,19],.c [5,9,23,41,19,1],.c [5,7,39,9,41,19],.c [5,7,39,41,3,33]]]
theorem pass007 : Refutes rec007 := from_check rec007 tree007 (by decide +kernel)
def tree009 : Tree := .b 5 [.c [5,7,4,18,9,19],.c [5,7,4,1,9,19],.c [5,7,4,18,1,9],.c [5,7,20,2,3,25],.c [5,23,4,18,1,9],.c [5,7,25,3,2,20]]
theorem pass009 : Refutes rec009 := from_check rec009 tree009 (by decide +kernel)
def tree017 : Tree := .b 7 [.b 7 [.c [7,33,4,9,36],.c [7,33,1,9,41],.c [7,33,1,4,36],.c [7,1,9,33,41],.c [7,1,33,4,36],.c [7,1,4,33,36]],.b 7 [.c [7,4,9,36,33],.c [7,1,9,4,33],.c [7,1,4,9,33],.c [7,1,9,33,36],.c [7,1,4,9,33],.c [7,1,4,33,36]],.b 7 [.c [7,4,9,41,33],.c [7,1,9,4,33],.c [7,1,4,9,33],.c [7,1,9,33,41],.c [7,1,9,4,33],.c [7,1,4,33,41]],.b 7 [.c [7,4,9,36,41],.c [7,36,4,9,41],.c [7,4,36,1,33],.c [7,36,1,9,33],.c [7,36,1,4,33],.c [7,4,1,36,33]],.b 7 [.c [7,4,9,36,41],.c [7,4,9,1,33],.c [7,4,9,1,33],.c [7,1,9,41,36],.c [7,1,4,9,33],.c [7,1,4,36,41]],.b 7 [.c [7,9,4,41,36],.c [7,9,41,1,33],.c [7,41,4,9,36],.c [7,9,1,41,33],.c [7,41,1,9,33],.c [7,41,1,4,33]]]
theorem pass017 : Refutes rec017 := from_check rec017 tree017 (by decide +kernel)
def tree018 : Tree := .b 7 [.b 7 [.c [7,10,42,33,4,9],.c [7,10,42,33,1,9],.c [7,10,42,33,1,4],.c [7,10,42,1,9,33],.c [7,10,42,1,33,4],.c [7,10,42,1,4,33],.c [7,26,1,4,9,33]],.b 7 [.c [7,10,42,4,9,36],.c [7,10,42,1,9,4],.c [7,10,42,1,4,9],.c [7,10,42,1,33,36],.c [7,10,42,1,4,9],.c [7,10,42,1,4,33],.c [7,26,1,4,9,33]],.b 7 [.c [7,10,42,4,9,41],.c [7,10,42,1,9,4],.c [7,10,42,1,4,9],.c [7,10,42,1,9,33],.c [7,10,42,1,9,4],.c [7,10,42,1,4,33],.c [7,26,1,4,9,33]],.b 7 [.c [7,10,42,4,9,36],.c [7,10,42,36,4,33],.c [7,10,42,4,36,1],.c [7,10,42,36,1,9],.c [7,10,42,36,1,4],.c [7,10,42,4,1,36],.c [7,26,4,1,9,36]],.b 7 [.c [7,10,42,4,9,36],.c [7,10,42,4,9,1],.c [7,10,42,4,9,1],.c [7,10,42,1,9,41],.c [7,10,42,1,4,9],.c [7,10,42,1,4,36],.c [7,26,1,4,9,36]],.b 7 [.c [7,10,42,9,4,41],.c [7,10,42,9,41,1],.c [7,10,42,41,4,9],.c [7,10,42,9,1,41],.c [7,10,42,41,1,9],.c [7,10,42,41,1,4],.c [7,26,9,1,4,41]],.b 7 [.c [7,10,42,4,9,36],.c [7,10,42,33,36,41],.c [7,10,42,4,36,33],.c [7,10,42,1,33,36],.c [7,10,42,1,33,36],.c [7,10,42,1,4,33],.c [7,42,1,4,33,9]]]
theorem pass018 : Refutes rec018 := from_check rec018 tree018 (by decide +kernel)
def tree022 : Tree := .b 3 [.c [3,7,17,2],.c [3,7,1,4],.c [3,7,20,1],.c [3,23,1,4]]
theorem pass022 : Refutes rec022 := from_check rec022 tree022 (by decide +kernel)
def tree032 : Tree := .b 5 [.b 5 [.c [5,7,39,33,9],.c [5,7,39,1,9],.c [5,7,39,33,1],.c [5,7,39,1,9],.c [5,23,1,6,25],.c [5,7,39,1,6]],.b 5 [.c [5,7,39,2,9],.c [5,7,39,1,9],.c [5,7,39,1,6],.c [5,7,39,1,9],.c [5,23,1,6,25],.c [5,7,39,1,6]],.b 5 [.c [5,7,39,9,2],.c [5,7,39,1,9],.c [5,7,39,1,6],.c [5,7,39,9,1],.c [5,23,1,6,18],.c [5,7,39,1,6]],.b 5 [.c [5,7,39,2,9],.c [5,7,39,1,6],.c [5,7,39,2,9],.c [5,7,39,1,9],.c [5,23,1,6,25],.c [5,7,39,1,6]],.c [5,23,1,6,18,25],.b 5 [.c [5,7,39,9,2],.c [5,7,39,9,1],.c [5,7,39,41,9],.c [5,7,39,9,1],.c [5,23,9,1,41],.c [5,7,39,41,1]]]
theorem pass032 : Refutes rec032 := from_check rec032 tree032 (by decide +kernel)
def tree045 : Tree := .b 1 [.b 1 [.c [1,34],.c [19,1],.c [2,3]],.b 1 [.c [18,1],.c [1,35],.c [3,2]],.c [1,18,19]]
theorem pass045 : Refutes rec045 := from_check rec045 tree045 (by decide +kernel)
def tree046 : Tree := .b 7 [.c [7,17,2,3],.c [7,18,1,6],.c [7,19,1,6],.c [7,22,2,3]]
theorem pass046 : Refutes rec046 := from_check rec046 tree046 (by decide +kernel)
def tree056 : Tree := .b 10 [.b 10 [.c [10,33,9,2],.c [10,1,9,22],.c [10,33,1,6],.c [10,1,9,22],.c [10,1,6,25]],.b 10 [.c [10,2,9,17],.c [10,1,9,33],.c [10,1,6,25],.c [10,1,9,33],.c [10,1,6,25]],.b 10 [.c [10,9,2,41],.c [10,1,9,33],.c [10,1,6,33],.c [10,9,1,33],.c [10,1,6,33]],.b 10 [.c [10,2,9,17],.c [10,1,6,41],.c [10,2,9,17],.c [10,1,9,41],.c [10,1,6,19]],.b 10 [.c [10,9,2,17],.c [10,9,1,18],.c [10,41,9,2],.c [10,9,1,18],.c [10,1,6,38]]]
theorem pass056 : Refutes rec056 := from_check rec056 tree056 (by decide +kernel)
def tree066 : Tree := .b 5 [.c [5,7,17,2,6,25],.c [5,7,1,4,9,22],.c [5,7,1,18,9,22],.c [5,7,1,18,4,9],.c [5,23,1,18,4,9],.c [5,7,25,1,18,4]]
theorem pass066 : Refutes rec066 := from_check rec066 tree066 (by decide +kernel)
def tree068 : Tree := .b 6 [.b 6 [.c [6,7,39,33,4],.c [6,7,39,33,1],.c [6,7,39,1,10],.c [6,7,39,1,4],.c [6,23,1,4,33],.c [6,7,39,1,4]],.b 6 [.c [6,7,39,4,5],.c [6,7,39,1,10],.c [6,7,39,1,10],.c [6,7,39,1,4],.c [6,23,1,4,33],.c [6,7,39,4,1]],.b 6 [.c [6,7,39,4,5],.c [6,7,39,36,4],.c [6,7,39,36,1],.c [6,7,39,4,1],.c [6,23,4,1,36],.c [6,7,39,4,1]],.b 6 [.c [6,7,39,4,5],.c [6,7,39,1,10],.c [6,7,39,1,10],.c [6,7,39,1,4],.c [6,23,1,4,33],.c [6,7,39,1,4]],.b 6 [.c [6,7,39,4,5],.c [6,7,39,33,36],.c [6,7,39,1,10],.c [6,7,39,1,4],.c [6,39,1,4,33],.c [6,7,39,1,4]],.b 6 [.c [6,7,39,4,5],.c [6,7,39,4,5],.c [6,7,39,1,10],.c [6,7,39,1,4],.c [6,23,1,10,20],.c [6,7,39,1,4]]]
theorem pass068 : Refutes rec068 := from_check rec068 tree068 (by decide +kernel)
def tree075 : Tree := .b 5 [.c [5,7,9,17,2],.c [5,7,9,1,4],.c [5,7,9,20,1],.c [5,23,9,1,4],.c [5,25,7,1,4]]
theorem pass075 : Refutes rec075 := from_check rec075 tree075 (by decide +kernel)
def tree086 : Tree := .b 6 [.b 6 [.c [6,33,8],.c [6,33,1],.c [6,1,8],.c [6,1,33]],.b 6 [.c [6,8,33],.c [6,1,8],.c [6,1,8],.c [6,1,33]],.b 6 [.c [6,4,40],.c [6,8,1],.c [6,1,8],.c [6,1,33]],.b 6 [.c [6,8,40],.c [6,8,1],.c [6,40,1],.c [6,40,1]]]
theorem pass086 : Refutes rec086 := from_check rec086 tree086 (by decide +kernel)
def tree090 : Tree := .b 7 [.b 7 [.c [7,9,41,33],.c [7,9,41,33],.c [7,9,41,1],.c [7,9,41,1],.c [7,25,1,8]],.b 7 [.c [7,9,41,8],.c [7,9,41,1],.c [7,9,41,1],.c [7,9,41,1],.c [7,25,1,8]],.b 7 [.c [7,9,41,4],.c [7,9,41,8],.c [7,9,41,1],.c [7,9,41,1],.c [7,25,1,8]],.b 7 [.c [7,9,41,8],.c [7,9,41,8],.c [7,9,41,40],.c [7,9,41,40],.c [7,25,8,1]],.c [7,25,1,8,18]]
theorem pass090 : Refutes rec090 := from_check rec090 tree090 (by decide +kernel)
def tree098 : Tree := .c [1,2,5,6,7]
theorem pass098 : Refutes rec098 := from_check rec098 tree098 (by decide +kernel)
def tree112 : Tree := .b 7 [.c [7,17,2,5],.c [7,18,1,10],.c [7,21,1,10],.c [7,26,2,5]]
theorem pass112 : Refutes rec112 := from_check rec112 tree112 (by decide +kernel)
def tree114 : Tree := .c [1,2,6,7,8]
theorem pass114 : Refutes rec114 := from_check rec114 tree114 (by decide +kernel)
def tree119 : Tree := .c [1,2,6,7,9,10]
theorem pass119 : Refutes rec119 := from_check rec119 tree119 (by decide +kernel)
def tree125 : Tree := .c [1,2,7,8]
theorem pass125 : Refutes rec125 := from_check rec125 tree125 (by decide +kernel)
def tree133 : Tree := .b 1 [.b 1 [.c [1,7,39,4,10,35],.c [1,7,39,3,35,40],.c [1,7,39,3,8,21],.c [1,7,39,3,8,26],.c [1,23,3,8,20,26],.c [1,7,39,3,10,20],.c [1,7,39,3,8,21]],.b 1 [.c [1,7,39,4,40,10],.c [1,7,39,3,10,35],.c [1,7,39,4,40,6],.c [1,7,39,4,10,19],.c [1,23,4,6,19,40],.c [1,7,39,3,10,40],.c [1,7,39,4,6,21]],.b 1 [.c [1,7,39,5,8,19],.c [1,7,39,5,37,38],.c [1,7,39,3,8,35],.c [1,7,39,5,8,19],.c [1,23,5,6,19,24],.c [1,7,39,5,6,20],.c [1,7,39,3,8,22]],.b 1 [.c [1,7,39,38,4,36],.c [1,7,39,3,35,40],.c [1,7,39,3,8,21],.c [1,7,39,38,4,10],.c [1,23,6,4,21,24],.c [1,7,39,6,5,20],.c [1,7,39,6,4,21]],.b 1 [.c [1,7,39,4,10,19],.c [1,7,39,3,35,40],.c [1,7,39,3,8,21],.c [1,7,39,4,10,19],.c [1,39,3,8,20,22],.c [1,7,39,3,10,20],.c [1,7,39,3,8,21]],.b 1 [.c [1,7,39,4,10,19],.c [1,7,39,40,3,35],.c [1,7,39,4,6,21],.c [1,7,39,8,5,19],.c [1,23,8,3,21,22],.c [1,7,39,40,3,10],.c [1,7,39,8,3,21]],.b 1 [.c [1,7,39,5,8,19],.c [1,7,39,5,37,38],.c [1,7,39,42,3,35],.c [1,7,39,10,4,19],.c [1,23,10,3,20,22],.c [1,7,39,10,3,20],.c [1,7,39,42,3,8]]]
theorem pass133 : Refutes rec133 := from_check rec133 tree133 (by decide +kernel)
def tree139 : Tree := .c [1,3,4,5,7,8]
theorem pass139 : Refutes rec139 := from_check rec139 tree139 (by decide +kernel)
def tree151 : Tree := .b 7 [.c [7,17,3,4,22],.c [7,1,4,9,22],.c [7,20,1,19,6],.c [7,1,19,9,4],.c [7,1,19,4,22]]
theorem pass151 : Refutes rec151 := from_check rec151 tree151 (by decide +kernel)
def tree156 : Tree := .b 4 [.c [4,8,7,10,17,3],.c [4,7,8,10,1,9],.c [4,23,8,10,1,9],.c [7,10,24,1,9,19],.c [4,7,8,10,25,1],.c [4,26,7,8,1,9]]
theorem pass156 : Refutes rec156 := from_check rec156 tree156 (by decide +kernel)
def tree172 : Tree := .c [1,3,6,7,8]
theorem pass172 : Refutes rec172 := from_check rec172 tree172 (by decide +kernel)
def tree185 : Tree := .b 1 [.b 1 [.c [1,6,38,7,39],.c [1,6,38,7,39],.c [1,7,39,22,4],.c [1,6,38,23,4],.c [1,6,38,7,39],.c [1,6,38,7,39]],.b 1 [.c [1,6,38,7,39],.c [1,6,38,7,39],.c [1,7,39,22,5],.c [1,6,38,23,5],.c [1,6,38,7,39],.c [1,6,38,7,39]],.c [1,22,7,4,10,21],.c [1,23,6,4,10,21],.c [1,6,7,24,4,10],.c [1,6,7,26,5,8]]
theorem pass185 : Refutes rec185 := from_check rec185 tree185 (by decide +kernel)
def tree186 : Tree := .b 1 [.c [1,5,7,20,6],.c [1,21,7,4,9],.c [1,5,7,4,9],.c [1,23,5,4,9],.c [1,5,7,25,4]]
theorem pass186 : Refutes rec186 := from_check rec186 tree186 (by decide +kernel)
def tree191 : Tree := .c [1,4,5,7,8]
theorem pass191 : Refutes rec191 := from_check rec191 tree191 (by decide +kernel)
def tree194 : Tree := .b 1 [.b 1 [.c [1,7,39,5],.c [1,7,39,4],.c [1,23,4,10],.c [1,7,39,4],.c [1,7,39,4]],.b 1 [.c [1,7,39,5],.c [1,7,39,4],.c [1,23,5,8],.c [1,7,39,4],.c [1,7,39,5]],.c [1,23,4,10,21],.c [1,7,24,4,10],.c [1,7,26,5,8]]
theorem pass194 : Refutes rec194 := from_check rec194 tree194 (by decide +kernel)
def tree201 : Tree := .b 1 [.c [1,7,10,24,20,6],.c [1,7,8,10,4,9],.c [1,23,8,10,4,9],.c [1,24,7,10,4,9],.c [1,7,8,10,25,4],.c [1,26,7,8,4,9]]
theorem pass201 : Refutes rec201 := from_check rec201 tree201 (by decide +kernel)
def tree205 : Tree := .c [1,4,6,7,10]
theorem pass205 : Refutes rec205 := from_check rec205 tree205 (by decide +kernel)
def tree213 : Tree := .c [1,4,7,9,10]
theorem pass213 : Refutes rec213 := from_check rec213 tree213 (by decide +kernel)
def tree221 : Tree := .c [1,5,7,8,9,10]
theorem pass221 : Refutes rec221 := from_check rec221 tree221 (by decide +kernel)
def tree229 : Tree := .c [1,6,7,8,10]
theorem pass229 : Refutes rec229 := from_check rec229 tree229 (by decide +kernel)
def tree240 : Tree := .b 5 [.b 5 [.c [5,7,39,4,9],.c [5,7,39,4,9],.c [5,7,39,2,9],.c [5,7,39,2,9],.c [5,23,2,9,20],.c [5,7,39,2,20]],.b 5 [.c [5,7,39,4,3],.c [5,7,39,4,9],.c [5,7,39,2,9],.c [5,7,39,2,9],.c [5,23,3,4,25],.c [5,7,39,3,4]],.b 5 [.c [5,7,39,4,9],.c [5,7,39,4,9],.c [5,7,39,36,9],.c [5,7,39,36,4],.c [5,23,4,3,25],.c [5,7,39,4,3]],.b 5 [.c [5,7,39,4,9],.c [5,7,39,9,4],.c [5,7,39,9,2],.c [5,7,39,4,3],.c [5,23,4,3,18],.c [5,7,39,4,3]],.c [5,23,4,3,18,25],.b 5 [.c [5,7,39,9,4],.c [5,7,39,9,4],.c [5,7,39,9,2],.c [5,7,39,41,9],.c [5,23,9,2,20],.c [5,7,39,41,4]]]
theorem pass240 : Refutes rec240 := from_check rec240 tree240 (by decide +kernel)
def tree247 : Tree := .c [2,3,4,5,7,9]
theorem pass247 : Refutes rec247 := from_check rec247 tree247 (by decide +kernel)
def tree251 : Tree := .b 7 [.b 7 [.c [7,34,8,3],.c [7,2,8,22],.c [7,34,2,6],.c [7,2,8,22],.c [7,2,6,24]],.b 7 [.c [7,3,8,18],.c [7,2,8,34],.c [7,2,6,24],.c [7,2,8,34],.c [7,2,6,24]],.b 7 [.c [7,8,3,40],.c [7,2,8,34],.c [7,2,6,34],.c [7,8,2,34],.c [7,2,6,34]],.b 7 [.c [7,3,8,18],.c [7,2,6,40],.c [7,3,8,18],.c [7,2,8,40],.c [7,2,6,20]],.b 7 [.c [7,8,3,18],.c [7,8,2,19],.c [7,40,8,3],.c [7,8,2,19],.c [7,40,2,6]]]
theorem pass251 : Refutes rec251 := from_check rec251 tree251 (by decide +kernel)
def tree252 : Tree := .b 7 [.b 7 [.c [7,8,9,34,40],.c [7,8,2,9,40],.c [7,9,2,8,40],.c [7,2,8,9,40],.c [7,2,9,24,19],.c [7,2,8,25,20]],.b 7 [.c [7,8,9,41,34],.c [7,8,9,2,40],.c [7,9,2,8,40],.c [7,2,8,9,40],.c [7,9,2,41,34],.c [7,8,2,20,25]],.b 7 [.c [7,8,9,40,34],.c [7,8,2,9,19],.c [7,8,9,2,40],.c [7,8,40,34,2],.c [7,9,2,19,41],.c [7,8,2,40,34]],.b 7 [.c [7,8,9,40,41],.c [7,9,8,2,40],.c [7,8,9,2,40],.c [7,8,40,41,9],.c [7,9,2,41,40],.c [7,8,2,40,20]],.b 7 [.c [7,8,9,40,41],.c [7,8,9,2,19],.c [7,40,41,9,8],.c [7,8,40,34,41],.c [7,40,41,9,2],.c [7,8,2,40,34]],.b 7 [.c [7,9,8,40,41],.c [7,9,8,2,19],.c [7,9,41,40,8],.c [7,41,40,8,2],.c [7,9,2,41,40],.c [7,41,40,8,2]]]
theorem pass252 : Refutes rec252 := from_check rec252 tree252 (by decide +kernel)
def tree273 : Tree := .c [2,3,5,7,9]
theorem pass273 : Refutes rec273 := from_check rec273 tree273 (by decide +kernel)
def tree281 : Tree := .c [2,3,6,7,8]
theorem pass281 : Refutes rec281 := from_check rec281 tree281 (by decide +kernel)
def tree286 : Tree := .b 7 [.c [7,10,18,3,6],.c [7,10,19,2,9],.c [7,10,22,2,9],.c [7,10,25,3,6],.c [7,26,2,9,19]]
theorem pass286 : Refutes rec286 := from_check rec286 tree286 (by decide +kernel)
def tree293 : Tree := .c [2,3,7,9,10]
theorem pass293 : Refutes rec293 := from_check rec293 tree293 (by decide +kernel)
def tree305 : Tree := .b 2 [.c [2,5,20,6],.c [2,21,4,9],.c [2,5,4,9],.c [2,5,25,4]]
theorem pass305 : Refutes rec305 := from_check rec305 tree305 (by decide +kernel)
def tree319 : Tree := .c [2,4,6]
theorem pass319 : Refutes rec319 := from_check rec319 tree319 (by decide +kernel)
def tree331 : Tree := .b 7 [.c [7,9,10,18,4],.c [7,9,10,2,8],.c [7,9,10,24,2],.c [7,25,10,2,8],.c [7,26,9,2,8]]
theorem pass331 : Refutes rec331 := from_check rec331 tree331 (by decide +kernel)
def tree332 : Tree := .b 7 [.c [7,10,18,4],.c [7,10,2,8],.c [7,10,24,2],.c [7,26,2,8]]
theorem pass332 : Refutes rec332 := from_check rec332 tree332 (by decide +kernel)
def tree337 : Tree := .c [2,5,6,7,8,9,10]
theorem pass337 : Refutes rec337 := from_check rec337 tree337 (by decide +kernel)
def tree345 : Tree := .c [2,5,7,8,9,10]
theorem pass345 : Refutes rec345 := from_check rec345 tree345 (by decide +kernel)
def tree353 : Tree := .c [2,7,8]
theorem pass353 : Refutes rec353 := from_check rec353 tree353 (by decide +kernel)
def tree374 : Tree := .c [3,4,5,8,9]
theorem pass374 : Refutes rec374 := from_check rec374 tree374 (by decide +kernel)
def tree387 : Tree := .b 7 [.c [7,8,9,19,5,6],.c [7,8,9,21,3,10],.c [7,8,9,22,3,10],.c [7,24,9,3,10,21],.c [7,25,8,3,10,21],.c [7,8,9,26,5,6]]
theorem pass387 : Refutes rec387 := from_check rec387 tree387 (by decide +kernel)
def tree389 : Tree := .c [3,5,6,7,9]
theorem pass389 : Refutes rec389 := from_check rec389 tree389 (by decide +kernel)
def tree399 : Tree := .c [3,5,7,10]
theorem pass399 : Refutes rec399 := from_check rec399 tree399 (by decide +kernel)
def tree416 : Tree := .b 7 [.c [7,10,20,6],.c [7,10,4,9],.c [7,10,25,4],.c [7,26,4,9]]
theorem pass416 : Refutes rec416 := from_check rec416 tree416 (by decide +kernel)
def tree417 : Tree := .c [4,6,7,10]
theorem pass417 : Refutes rec417 := from_check rec417 tree417 (by decide +kernel)
def tree428 : Tree := .c [4,8,9,10]
theorem pass428 : Refutes rec428 := from_check rec428 tree428 (by decide +kernel)
def tree436 : Tree := .c [5,6,7,9]
theorem pass436 : Refutes rec436 := from_check rec436 tree436 (by decide +kernel)
def tree444 : Tree := .c [5,6,9,10]
theorem pass444 : Refutes rec444 := from_check rec444 tree444 (by decide +kernel)
def tree452 : Tree := .c [7,8,10]
theorem pass452 : Refutes rec452 := from_check rec452 tree452 (by decide +kernel)
theorem passBatch6 : ∀ b ∈ batch6, Refutes b := by
  refine List.forall_mem_cons.mpr ⟨pass000,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass002,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass007,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass009,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass017,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass018,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass022,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass032,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass045,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass046,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass056,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass066,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass068,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass075,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass086,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass090,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass098,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass112,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass114,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass119,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass125,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass133,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass139,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass151,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass156,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass172,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass185,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass186,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass191,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass194,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass201,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass205,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass213,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass221,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass229,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass240,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass247,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass251,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass252,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass273,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass281,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass286,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass293,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass305,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass319,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass331,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass332,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass337,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass345,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass353,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass374,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass387,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass389,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass399,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass416,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass417,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass428,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass436,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass444,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass452,?_⟩
  simp

end RationalSparse.Range
