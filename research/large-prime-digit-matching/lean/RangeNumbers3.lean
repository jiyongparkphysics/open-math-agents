import RangeIndex
import RationalRecords
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace RationalSparse.Range
def tree006 : Tree := .b 3 [.b 3 [.c [3,5,37,7,39],.c [3,5,37,7,39],.c [3,5,37,7,39],.c [3,7,39,21,1],.c [3,5,37,23,1],.c [3,5,37,7,39]],.b 3 [.c [3,5,37,7,39],.c [3,5,37,7,39],.c [3,5,37,7,39],.c [3,7,39,21,1],.c [3,5,37,23,1],.c [3,5,37,7,39]],.b 3 [.c [3,5,37,7,39],.c [3,5,37,7,39],.c [3,5,37,7,39],.c [3,7,39,21,1],.c [3,5,37,23,1],.c [3,5,37,7,39]],.c [3,21,7,1,8,18],.c [3,23,5,1,8,18],.b 3 [.c [3,5,37,7,39],.c [3,5,37,7,39],.c [3,5,37,7,39],.c [3,7,39,21,8],.c [3,5,37,23,8],.c [3,5,37,7,39]]]
theorem pass006 : Refutes rec006 := from_check rec006 tree006 (by decide +kernel)
def tree011 : Tree := .b 3 [.b 3 [.c [3,7,39,33,4],.c [3,7,39,33,1],.c [3,7,39,1,10],.c [3,7,39,1,4],.c [3,23,1,4,33],.c [3,7,39,1,4]],.b 3 [.c [3,7,39,4,5],.c [3,7,39,1,10],.c [3,7,39,1,10],.c [3,7,39,1,4],.c [3,23,1,4,33],.c [3,7,39,4,1]],.b 3 [.c [3,7,39,4,5],.c [3,7,39,36,4],.c [3,7,39,36,1],.c [3,7,39,4,1],.c [3,23,4,1,36],.c [3,7,39,4,1]],.b 3 [.c [3,7,39,4,5],.c [3,7,39,1,10],.c [3,7,39,1,10],.c [3,7,39,1,4],.c [3,23,1,4,33],.c [3,7,39,1,4]],.b 3 [.c [3,7,39,4,5],.c [3,7,39,33,36],.c [3,7,39,1,10],.c [3,7,39,1,4],.c [3,39,1,4,33],.c [3,7,39,1,4]],.b 3 [.c [3,7,39,4,5],.c [3,7,39,4,5],.c [3,7,39,1,10],.c [3,7,39,1,4],.c [3,23,1,10,20],.c [3,7,39,1,4]]]
theorem pass011 : Refutes rec011 := from_check rec011 tree011 (by decide +kernel)
def tree016 : Tree := .b 7 [.b 7 [.c [7,10,42,33,8,3],.c [7,10,42,33,8,40],.c [7,10,42,1,8,22],.c [7,10,42,1,6,24],.c [7,10,42,1,8,22],.c [7,10,42,1,6,24],.c [7,26,1,6,24,19]],.b 7 [.c [7,10,42,8,3,33],.c [7,10,42,8,1,22],.c [7,10,42,1,8,33],.c [7,10,42,1,6,24],.c [7,10,42,1,8,19],.c [7,10,42,1,6,24],.c [7,26,1,6,19,24]],.b 7 [.c [7,10,42,3,8,17],.c [7,10,42,3,8,17],.c [7,10,42,1,8,20],.c [7,10,42,1,6,24],.c [7,10,42,1,8,18],.c [7,10,42,1,6,24],.c [7,26,1,6,24,33]],.b 7 [.c [7,10,42,8,3,17],.c [7,10,42,8,3,17],.c [7,10,42,1,8,19],.c [7,10,42,1,6,33],.c [7,10,42,8,1,40],.c [7,10,42,1,6,33],.c [7,26,1,6,19,33]],.b 7 [.c [7,10,42,3,8,17],.c [7,10,42,3,8,17],.c [7,10,42,1,8,20],.c [7,10,42,1,6,20],.c [7,10,42,1,8,18],.c [7,10,42,1,6,18],.c [7,26,1,6,24,38]],.b 7 [.c [7,10,42,8,3,17],.c [7,10,42,8,3,17],.c [7,10,42,8,1,19],.c [7,10,42,40,1,33],.c [7,10,42,8,1,19],.c [7,10,42,40,1,6],.c [7,26,8,1,40,33]],.b 7 [.c [7,10,42,8,3,17],.c [7,10,42,8,3,17],.c [7,10,42,1,8,19],.c [7,10,42,1,6,20],.c [7,10,42,1,8,18],.c [7,10,42,1,6,18],.c [7,42,1,6,19,24]]]
theorem pass016 : Refutes rec016 := from_check rec016 tree016 (by decide +kernel)
def tree020 : Tree := .b 1 [.b 1 [.b 1 [.b 1 [.c [1,70],.c [19,70],.c [70,1],.c [19,70],.c [70,1]],.c [19,56,1],.c [56,1,6],.c [56,19,1],.c [56,1,6]],.b 19 [.c [3,8,17],.c [1,6,56],.c [1,6,56],.c [3,56,17],.c [17,24,54]],.b 40 [.c [17,22,3],.c [8,3,17],.c [1,8,17],.c [8,17,22],.c [1,8,17]],.c [40,19,1,8],.b 40 [.c [8,3,17],.c [8,3,17],.c [1,8,54],.c [8,17,22],.c [54,1,8]]],.b 1 [.b 1 [.c [1,40,51],.c [1,8,19],.c [1,6,40],.c [8,1,19],.c [40,54,1]],.c [1,8,35,40],.c [1,6,24,38],.c [35,40,1,8],.c [35,40,1,6]],.b 1 [.b 1 [.c [1,56,38],.c [1,8,19],.c [1,6,51],.c [8,1,19],.c [56,38,1]],.c [1,8,40,19],.b 1 [.c [1,56,22],.c [1,8,56],.c [1,56,6],.c [56,1,8],.c [56,1,6]],.c [40,1,8,19],.c [40,1,6,35]],.b 1 [.b 1 [.c [1,40,51],.c [19,1,8],.c [1,6,40],.c [8,1,19],.c [1,6,40]],.c [1,8,19,38],.c [1,6,24,35],.c [1,8,19,38],.c [1,6,20,35]],.b 1 [.b 1 [.c [1,38,52],.c [19,1,8],.c [1,6,51],.c [8,1,19],.c [1,6,38]],.c [1,8,19,36],.c [1,6,35,40],.c [1,8,19,34],.c [1,6,20,38]]]
theorem pass020 : Refutes rec020 := from_check rec020 tree020 (by decide +kernel)
def tree036 : Tree := .b 1 [.b 1 [.b 1 [.b 1 [.c [1,66],.c [19,1],.c [21,1],.c [2,5],.c [2,3]],.c [19,1,10],.c [21,1,6],.c [2,5,19],.c [2,3,21]],.c [19,1,10,38],.c [21,1,6,42],.c [2,5,19,34],.c [2,3,21,34]],.b 1 [.c [18,1,35,42],.c [1,10,35,42],.c [1,6,35,21],.c [35,42,3,2],.c [35,42,5,2]],.b 1 [.c [18,1,35,42],.c [1,10,37,19],.c [1,6,35,42],.c [37,38,3,2],.c [37,38,5,2]],.b 1 [.c [1,18,35,42],.c [1,10,19,34],.c [1,6,21,35],.c [1,10,19,34],.c [1,6,21,35]],.b 1 [.c [1,18,35,42],.c [1,10,19,37],.c [1,6,21,34],.c [1,10,19,37],.c [1,6,21,34]]]
theorem pass036 : Refutes rec036 := from_check rec036 tree036 (by decide +kernel)
def tree037 : Tree := .c [1,2,3,5,7,8]
theorem pass037 : Refutes rec037 := from_check rec037 tree037 (by decide +kernel)
def tree039 : Tree := .b 7 [.c [7,8,9,19,18,10,21],.c [7,8,9,19,18,1,10],.c [7,8,9,1,10,18,21],.c [7,8,9,19,21,1,10],.c [7,24,9,19,1,10,18],.c [7,8,25,3,2,5,26],.c [7,8,9,19,1,18,21]]
theorem pass039 : Refutes rec039 := from_check rec039 tree039 (by decide +kernel)
def tree049 : Tree := .b 7 [.b 7 [.c [7,8,40,10,42,33],.c [8,40,10,42,1,7],.c [7,8,40,10,42,33],.c [7,8,40,10,42,1],.c [7,10,42,24,1,6],.c [7,8,40,10,42,1],.c [7,8,40,26,1,6]],.b 7 [.c [8,40,10,42,7,17],.c [7,8,40,10,42,34],.c [7,8,40,10,42,1],.c [7,8,40,10,42,1],.c [7,10,42,24,1,6],.c [7,8,40,10,42,1],.c [7,8,40,26,1,6]],.b 7 [.c [7,8,40,10,42,9],.c [7,8,40,10,42,1],.c [7,8,40,10,42,1],.c [7,8,40,10,42,9],.c [7,10,42,24,1,6],.c [7,8,40,10,42,1],.c [7,8,40,26,1,6]],.b 7 [.c [7,8,40,10,42,2],.c [7,8,40,10,42,1],.c [7,8,40,10,42,2],.c [7,8,40,10,42,1],.c [7,10,42,24,1,6],.c [7,8,40,10,42,1],.c [7,8,40,26,1,6]],.c [7,24,10,1,6,18,25],.b 7 [.c [7,8,40,10,42,9],.c [7,8,40,10,42,9],.c [7,8,40,10,42,41],.c [7,8,40,10,42,9],.c [10,24,7,9,1,41],.c [7,8,40,10,42,41],.c [7,8,26,9,1,41]],.c [7,26,8,1,6,18,25]]
theorem pass049 : Refutes rec049 := from_check rec049 tree049 (by decide +kernel)
def tree055 : Tree := .b 1 [.b 1 [.c [1,9,34],.c [1,25,34],.c [34,1,9],.c [1,6,25]],.b 1 [.c [1,9,18],.b 1 [.c [18,1],.c [1,54],.c [9,1],.c [54,1]],.c [9,1,18],.c [41,1,6]],.b 1 [.c [1,9,18],.c [1,25,34],.c [1,9,18],.c [1,6,25]],.b 1 [.c [1,9,41],.c [1,41,22],.c [1,9,18],.c [1,41,6]]]
theorem pass055 : Refutes rec055 := from_check rec055 tree055 (by decide +kernel)
def tree058 : Tree := .b 2 [.c [7,8,2,9,19],.c [2,7,8,1,9],.c [2,23,8,1,9],.c [24,2,1,7,9],.c [2,7,8,25,1]]
theorem pass058 : Refutes rec058 := from_check rec058 tree058 (by decide +kernel)
def tree059 : Tree := .b 2 [.c [7,8,2,10,9,19],.c [2,7,8,10,1,9],.c [2,23,8,10,1,9],.c [24,2,1,7,9,19],.c [2,7,8,10,25,1],.c [2,26,7,8,1,9]]
theorem pass059 : Refutes rec059 := from_check rec059 tree059 (by decide +kernel)
def tree065 : Tree := .b 6 [.b 6 [.c [6,7,39,33,8,5],.c [6,7,39,33,8,40],.c [6,7,39,1,10,24],.c [6,7,39,1,8,26],.c [6,23,1,8,33,40],.c [6,7,39,1,10,24],.c [6,7,39,1,8,26]],.b 6 [.c [6,7,39,8,5,33],.c [6,7,39,8,1,26],.c [6,7,39,1,10,24],.c [6,7,39,1,8,33],.c [6,23,1,8,33,40],.c [6,7,39,1,10,24],.c [6,7,39,1,8,21]],.b 6 [.c [6,7,39,8,5,17],.c [6,7,39,8,5,17],.c [6,7,39,1,8,21],.c [6,7,39,1,8,21],.c [6,23,1,8,40,33],.c [6,7,39,1,10,33],.c [6,7,39,8,1,40]],.b 6 [.c [6,7,39,5,8,17],.c [6,7,39,5,8,17],.c [6,7,39,1,10,24],.c [6,7,39,1,8,20],.c [6,23,1,8,33,18],.c [6,7,39,1,10,24],.c [6,7,39,1,8,18]],.b 6 [.c [6,7,39,8,5,17],.c [6,7,39,8,5,17],.c [6,7,39,1,10,20],.c [6,7,39,1,8,20],.c [6,39,1,8,33,40],.c [6,7,39,1,10,18],.c [6,7,39,1,8,18]],.b 6 [.c [6,7,39,8,5,17],.c [6,7,39,8,5,17],.c [6,7,39,40,1,33],.c [6,7,39,8,1,21],.c [6,23,8,1,40,33],.c [6,7,39,40,1,10],.c [6,7,39,8,1,21]],.b 6 [.c [6,7,39,5,8,17],.c [6,7,39,5,8,17],.c [6,7,39,1,10,20],.c [6,7,39,1,8,20],.c [6,23,1,10,24,42],.c [6,7,39,1,10,18],.c [6,7,39,1,8,18]]]
theorem pass065 : Refutes rec065 := from_check rec065 tree065 (by decide +kernel)
def tree077 : Tree := .b 7 [.b 7 [.c [7,33,4,5],.c [7,33,1,10],.c [7,1,10,20],.c [7,1,4,26],.c [7,1,4,26]],.b 7 [.c [7,4,5,36],.c [7,1,10,33],.c [7,1,10,33],.c [7,1,4,33],.c [7,4,1,33]],.b 7 [.c [7,4,5,17],.c [7,36,4,5],.c [7,36,1,10],.c [7,4,1,21],.c [7,4,1,21]],.b 7 [.c [7,4,5,17],.c [7,1,10,20],.c [7,1,10,20],.c [7,1,4,33],.c [7,1,4,33]],.b 7 [.c [7,4,5,17],.c [7,4,5,17],.c [7,1,10,18],.c [7,1,4,36],.c [7,1,4,36]]]
theorem pass077 : Refutes rec077 := from_check rec077 tree077 (by decide +kernel)
def tree087 : Tree := .b 10 [.b 10 [.c [10,9,41,22,33],.c [10,9,41,22,1],.c [10,1,8,9,22],.c [10,1,8,9,41],.c [10,1,6,25,38],.c [10,1,8,6,25]],.b 10 [.c [10,9,41,22,2],.c [10,9,41,22,1],.c [10,1,8,9,22],.c [10,9,41,1,8],.c [10,9,41,22,24],.c [10,25,38,6,1]],.b 10 [.c [10,9,22,4,40],.c [10,8,1,6,25],.c [10,9,22,1,8],.c [10,9,41,1,8],.c [10,9,22,1,33],.c [10,6,25,38,1]],.b 10 [.c [10,6,8,25,40],.c [10,6,8,1,25],.c [10,6,41,1,8],.c [10,9,41,1,8],.c [10,6,1,25,33],.c [10,6,1,8,18]],.b 10 [.c [10,8,6,25,38],.c [10,8,1,6,25],.c [10,9,41,22,8],.c [10,8,1,9,41],.c [10,9,41,22,40],.c [10,8,1,6,25]],.c [10,25,6,1,8,18]]
theorem pass087 : Refutes rec087 := from_check rec087 tree087 (by decide +kernel)
def tree093 : Tree := .b 7 [.c [7,9,17,2],.c [7,9,1,4],.c [7,9,20,1],.c [7,25,1,4]]
theorem pass093 : Refutes rec093 := from_check rec093 tree093 (by decide +kernel)
def tree102 : Tree := .c [1,2,5,6,7,9]
theorem pass102 : Refutes rec102 := from_check rec102 tree102 (by decide +kernel)
def tree109 : Tree := .b 7 [.c [7,8,17,2,5],.c [7,8,18,1,10],.c [7,8,21,1,10],.c [7,24,1,10,18],.c [7,8,26,2,5]]
theorem pass109 : Refutes rec109 := from_check rec109 tree109 (by decide +kernel)
def tree116 : Tree := .c [1,2,6,7,8,9,10]
theorem pass116 : Refutes rec116 := from_check rec116 tree116 (by decide +kernel)
def tree122 : Tree := .c [1,2,6,9]
theorem pass122 : Refutes rec122 := from_check rec122 tree122 (by decide +kernel)
def tree130 : Tree := .c [1,2,7,10]
theorem pass130 : Refutes rec130 := from_check rec130 tree130 (by decide +kernel)
def tree135 : Tree := .b 7 [.c [7,17,4,9,22,10,21],.c [7,1,4,9,22,10,21],.c [7,20,1,5,26,19,6],.b 7 [.c [7,4,36,5,9,41],.c [7,1,33,37,4,9],.c [7,1,5,33,37,20],.c [7,1,33,37,4,9],.c [7,1,5,33,37,4],.c [7,1,5,33,37,4],.c [7,1,5,33,37,4]],.c [7,1,4,9,19,5,26],.b 7 [.c [7,4,9,5,17,26],.c [7,1,9,4,33,41],.c [7,1,9,5,20,26],.c [7,1,9,4,10,36],.c [7,1,9,4,36,41],.c [7,1,4,5,26,36],.c [7,1,9,4,5,33]],.b 7 [.c [7,4,10,36,42,9],.c [7,1,33,4,9,10],.c [7,1,33,5,19,6],.c [7,1,33,4,10,9],.c [7,1,33,4,9,19],.c [7,1,33,4,10,36],.c [7,1,33,4,9,36]]]
theorem pass135 : Refutes rec135 := from_check rec135 tree135 (by decide +kernel)
def tree141 : Tree := .b 7 [.c [7,17,3,4,10,21,24],.c [7,1,9,4,10,21,24],.c [7,1,9,19,20,5,8],.c [7,1,9,19,21,4,10],.c [7,1,9,19,24,4,10],.c [7,25,1,4,10,21,24],.c [7,1,9,19,26,5,8]]
theorem pass141 : Refutes rec141 := from_check rec141 tree141 (by decide +kernel)
def tree142 : Tree := .b 1 [.c [1,19,7,4,10,21],.b 1 [.c [1,7,39,19,4],.c [1,3,35,7,39],.c [1,3,35,7,39],.c [1,3,35,23,4],.c [1,3,35,7,39],.c [1,3,35,7,39]],.b 1 [.c [1,7,39,19,5],.c [1,3,35,7,39],.c [1,3,35,7,39],.c [1,3,35,23,5],.c [1,3,35,7,39],.c [1,3,35,7,39]],.c [1,23,3,4,10,21],.c [1,3,7,24,4,10],.c [1,3,7,26,5,8]]
theorem pass142 : Refutes rec142 := from_check rec142 tree142 (by decide +kernel)
def tree149 : Tree := .b 7 [.b 7 [.c [10,42,7,40,8,9],.c [7,1,10,42,33,9],.c [1,7,10,42,9,8],.c [7,1,10,42,33,9],.c [7,1,10,42,33,9],.c [7,1,10,42,33,4],.c [7,1,26,33,9,4]],.b 7 [.c [7,10,42,17,41,9],.c [7,1,10,42,33,9],.c [7,10,42,1,33,9],.c [7,10,42,1,33,9],.c [7,10,42,1,33,4],.c [7,10,42,1,33,25],.c [7,26,1,33,9,41]],.b 7 [.c [7,10,42,17,4,9],.c [7,10,42,1,33,9],.c [7,10,42,1,33,9],.c [7,10,42,1,33,4],.c [7,10,42,1,33,4],.c [7,10,42,1,33,4],.c [7,26,1,33,4,9]],.c [7,10,1,9,19,4,24],.b 7 [.c [7,10,42,8,9,17],.c [7,10,42,1,33,8],.c [7,10,42,1,33,8],.c [7,10,42,1,33,8],.c [10,42,1,33,9,41],.c [10,42,1,33,8,40],.c [26,1,33,7,8,9]],.b 7 [.c [7,10,42,9,4,17],.c [7,10,42,1,9,33],.c [7,10,42,1,9,8],.c [7,10,42,1,9,4],.c [10,42,1,9,4,33],.c [7,10,42,1,33,41],.c [7,26,1,9,4,24]],.c [7,26,1,9,4,19,24]]
theorem pass149 : Refutes rec149 := from_check rec149 tree149 (by decide +kernel)
def tree152 : Tree := .b 7 [.c [7,10,17,3,4,22],.c [7,10,1,4,9,22],.c [7,10,20,1,19,6],.c [7,10,1,19,9,4],.c [7,10,1,19,4,22],.c [7,26,1,19,9,4]]
theorem pass152 : Refutes rec152 := from_check rec152 tree152 (by decide +kernel)
def tree165 : Tree := .c [1,3,5,7,8]
theorem pass165 : Refutes rec165 := from_check rec165 tree165 (by decide +kernel)
def tree169 : Tree := .b 5 [.c [5,7,10,17,3],.c [5,7,10,1,9],.c [5,23,10,1,9],.c [5,7,10,25,1],.c [5,26,7,1,9]]
theorem pass169 : Refutes rec169 := from_check rec169 tree169 (by decide +kernel)
def tree187 : Tree := .b 1 [.c [1,5,7,10,20,6],.c [1,7,21,26,4,9],.c [1,5,7,10,4,9],.c [1,23,5,10,4,9],.c [1,5,7,10,25,4],.c [1,26,5,7,4,9]]
theorem pass187 : Refutes rec187 := from_check rec187 tree187 (by decide +kernel)
def tree188 : Tree := .c [1,4,5,6,7,10]
theorem pass188 : Refutes rec188 := from_check rec188 tree188 (by decide +kernel)
def tree198 : Tree := .c [1,4,6,7]
theorem pass198 : Refutes rec198 := from_check rec198 tree198 (by decide +kernel)
def tree203 : Tree := .b 1 [.c [1,7,20,6],.c [1,7,4,9],.c [1,23,4,9],.c [1,7,25,4]]
theorem pass203 : Refutes rec203 := from_check rec203 tree203 (by decide +kernel)
def tree210 : Tree := .c [1,4,7,8,9,10]
theorem pass210 : Refutes rec210 := from_check rec210 tree210 (by decide +kernel)
def tree218 : Tree := .c [1,5,6,7,8,10]
theorem pass218 : Refutes rec218 := from_check rec218 tree218 (by decide +kernel)
def tree226 : Tree := .c [1,6,7,8]
theorem pass226 : Refutes rec226 := from_check rec226 tree226 (by decide +kernel)
def tree234 : Tree := .c [1,7,8,10]
theorem pass234 : Refutes rec234 := from_check rec234 tree234 (by decide +kernel)
def tree244 : Tree := .b 3 [.b 5 [.c [5,7,39,9,8],.c [5,7,9,19,4],.c [5,7,39,9,2],.c [5,3,9,23,37],.c [5,3,7,39,9],.c [5,7,39,25,2]],.c [5,7,9,3,2,8],.c [3,21,7,9,2,8],.c [3,23,5,9,2,8],.c [3,5,7,9,24,2],.c [25,5,7,2,3,8]]
theorem pass244 : Refutes rec244 := from_check rec244 tree244 (by decide +kernel)
def tree245 : Tree := .b 3 [.b 7 [.c [7,9,39,8,5,41],.c [7,9,19,5,8,20],.c [7,9,3,2,10,24],.c [7,9,2,3,8,34],.c [7,3,9,39,5,34],.c [7,25,2,8,40,21],.c [7,3,9,2,8,41]],.b 7 [.c [7,9,3,8,5,40],.c [7,9,19,2,21,10],.c [7,3,9,41,39,40],.c [7,3,9,41,8,39],.c [7,3,9,39,41,2],.c [7,25,19,39,2,10],.c [7,3,9,41,8,2]],.b 7 [.c [7,9,3,5,8,18],.c [7,9,19,37,2,8],.c [7,3,9,41,5,8],.c [7,39,3,9,41,2],.c [7,3,9,41,24,42],.c [7,25,19,37,18,39],.c [7,3,9,39,41,2]],.b 3 [.c [39,9,3,5,24,41],.c [39,9,3,7,2,10],.c [39,9,3,2,7,8],.c [3,39,41,9,2,8],.c [3,7,39,25,2,10],.c [39,25,2,3,7,8],.c [3,7,39,25,2,8]],.b 3 [.c [7,39,9,40,3,5],.c [7,39,9,3,41,40],.c [7,39,9,3,2,21],.c [3,23,41,9,40,8],.c [3,7,39,9,41,40],.c [7,39,25,40,2,3],.c [3,7,39,25,8,2]],.b 25 [.c [3,9,7,23,8,5],.c [9,7,23,8,18,19],.c [3,9,7,23,18,19],.c [3,9,7,23,2,19],.c [3,9,23,2,8,18],.c [3,9,7,23,18,2],.c [3,9,7,23,8,42]],.b 3 [.c [7,39,9,3,40,37],.c [7,39,9,3,41,5],.c [7,39,9,3,41,2],.c [3,23,41,9,2,10],.c [3,7,39,25,2,10],.c [7,39,25,2,3,24],.c [3,7,39,25,2,8]]]
theorem pass245 : Refutes rec245 := from_check rec245 tree245 (by decide +kernel)
def tree264 : Tree := .b 5 [.c [5,7,18,3,6],.c [5,7,19,2,9],.c [5,7,22,2,9],.c [5,23,2,9,19],.c [5,7,25,3,6]]
theorem pass264 : Refutes rec264 := from_check rec264 tree264 (by decide +kernel)
def tree270 : Tree := .c [2,3,5,7,8,9]
theorem pass270 : Refutes rec270 := from_check rec270 tree270 (by decide +kernel)
def tree278 : Tree := .c [2,3,5,9,10]
theorem pass278 : Refutes rec278 := from_check rec278 tree278 (by decide +kernel)
def tree290 : Tree := .c [2,3,7,8,9,10]
theorem pass290 : Refutes rec290 := from_check rec290 tree290 (by decide +kernel)
def tree308 : Tree := .c [2,4,5,7]
theorem pass308 : Refutes rec308 := from_check rec308 tree308 (by decide +kernel)
def tree314 : Tree := .b 7 [.c [7,9,18,4,5],.c [7,9,20,2,10],.c [7,9,21,2,10],.c [7,25,2,10,20],.c [7,9,26,4,5]]
theorem pass314 : Refutes rec314 := from_check rec314 tree314 (by decide +kernel)
def tree321 : Tree := .b 6 [.c [6,7,18,4],.c [6,7,2,8],.c [6,23,2,8],.c [6,7,24,2]]
theorem pass321 : Refutes rec321 := from_check rec321 tree321 (by decide +kernel)
def tree329 : Tree := .b 7 [.c [7,18,4],.c [7,2,8],.c [7,24,2]]
theorem pass329 : Refutes rec329 := from_check rec329 tree329 (by decide +kernel)
def tree334 : Tree := .c [2,4,9,10]
theorem pass334 : Refutes rec334 := from_check rec334 tree334 (by decide +kernel)
def tree342 : Tree := .c [2,5,6,9,10]
theorem pass342 : Refutes rec342 := from_check rec342 tree342 (by decide +kernel)
def tree350 : Tree := .c [2,6,7,8,10]
theorem pass350 : Refutes rec350 := from_check rec350 tree350 (by decide +kernel)
def tree358 : Tree := .b 5 [.b 5 [.c [5,7,39,9,41],.c [5,7,39,3,8],.c [5,7,39,3,8],.c [5,23,3,8,9],.c [5,7,39,3,9],.c [5,7,39,3,8]],.c [5,7,9,3,8,20],.c [5,7,9,19,4,24],.c [5,23,9,3,8,20],.b 5 [.c [5,7,39,8,9],.c [5,7,39,8,3],.c [5,7,39,8,3],.c [5,23,8,9,3],.c [5,7,39,9,41],.c [7,39,8,3,25]],.c [5,7,25,19,24,4]]
theorem pass358 : Refutes rec358 := from_check rec358 tree358 (by decide +kernel)
def tree370 : Tree := .c [3,4,5,7,8,9]
theorem pass370 : Refutes rec370 := from_check rec370 tree370 (by decide +kernel)
def tree371 : Tree := .b 3 [.c [3,7,9,20,5,8],.c [3,7,9,21,4,10],.c [3,23,9,4,10,21],.c [3,7,9,24,4,10],.c [3,25,7,4,10,21],.c [3,7,9,26,5,8]]
theorem pass371 : Refutes rec371 := from_check rec371 tree371 (by decide +kernel)
def tree384 : Tree := .c [3,4,9]
theorem pass384 : Refutes rec384 := from_check rec384 tree384 (by decide +kernel)
def tree390 : Tree := .b 7 [.c [7,9,19,5,6],.c [7,9,21,3,10],.c [7,9,22,3,10],.c [7,25,3,10,21],.c [7,9,26,5,6]]
theorem pass390 : Refutes rec390 := from_check rec390 tree390 (by decide +kernel)
def tree396 : Tree := .c [3,5,7,8,10]
theorem pass396 : Refutes rec396 := from_check rec396 tree396 (by decide +kernel)
def tree407 : Tree := .b 5 [.c [5,8,20,6],.c [5,8,4,9],.c [5,24,4,9],.c [5,8,25,4]]
theorem pass407 : Refutes rec407 := from_check rec407 tree407 (by decide +kernel)
def tree410 : Tree := .c [4,5,8]
theorem pass410 : Refutes rec410 := from_check rec410 tree410 (by decide +kernel)
def tree425 : Tree := .c [4,7,9,10]
theorem pass425 : Refutes rec425 := from_check rec425 tree425 (by decide +kernel)
def tree433 : Tree := .c [5,6,7,8,9]
theorem pass433 : Refutes rec433 := from_check rec433 tree433 (by decide +kernel)
def tree441 : Tree := .c [5,6,8,9,10]
theorem pass441 : Refutes rec441 := from_check rec441 tree441 (by decide +kernel)
def tree449 : Tree := .c [5,7,8,10]
theorem pass449 : Refutes rec449 := from_check rec449 tree449 (by decide +kernel)
theorem passBatch3 : ∀ b ∈ batch3, Refutes b := by
  refine List.forall_mem_cons.mpr ⟨pass006,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass011,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass016,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass020,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass036,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass037,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass039,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass049,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass055,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass058,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass059,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass065,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass077,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass087,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass093,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass102,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass109,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass116,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass122,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass130,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass135,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass141,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass142,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass149,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass152,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass165,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass169,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass187,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass188,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass198,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass203,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass210,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass218,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass226,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass234,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass244,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass245,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass264,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass270,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass278,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass290,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass308,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass314,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass321,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass329,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass334,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass342,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass350,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass358,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass370,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass371,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass384,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass390,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass396,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass407,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass410,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass425,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass433,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass441,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass449,?_⟩
  simp

end RationalSparse.Range
